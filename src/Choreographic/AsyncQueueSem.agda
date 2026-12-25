{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- The per-channel queue semantics, as separate data, and how the marked
-- global types of AsyncStep.agda relate to it.
--
-- A configuration is a local type for every party and a first-in-first-out
-- queue for every ordered pair of parties.  A party whose local type is
-- `send r g L` may append g to the queue (itself , r); a party whose local
-- type is `recv s g L` may take g from the front of the queue (s , itself).
-- This is the asynchronous semantics of multiparty session types
-- (Honda, Yoshida, Carbone 2008), which the repository follows for its
-- global and local types; grades stand where labels and payloads would.
--
-- `cfg A` reads a marked global type as a configuration.  Results, for
-- states satisfying `Sound` (no self-message; no message in flight whose
-- sender takes part in an earlier unsent interaction), which every state
-- reachable from a well-formed global type does:
--
--   * every `AStep` is a queue step (`forward`);
--   * on choice-free states every queue step out of `cfg A` is an `AStep`
--     to a state with the same configuration (`backward`).
--
-- So on the choice-free fragment the marking is the queue semantics: a
-- receiver cannot skip an earlier message addressed to it in either.
-- Where it stops: at an unresolved choice a party outside it may already
-- have a send-headed local type, which the queue semantics lets it fire
-- and `AStep` does not (`choice-gap`).
-- Ledger AQ-1 to AQ-5.
open import ResourceAlgebra.Core

module Choreographic.AsyncQueueSem (R : ResourceAlgebra) where

open import ResourceAlgebra.Prelude
open import Choreographic.Party
open import Choreographic.Global      R
open import Choreographic.Local       R
open import Choreographic.Projection  R
open import Choreographic.AsyncStep   R
open ResourceAlgebra R

infixr 5 _∷_ _++_
data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

_++_ : {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

infixr 2 _×_
_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

----------------------------------------------------------------------
-- The queue semantics.

record Config : Set where
  constructor config
  field
    loc : Party → Local
    que : Party → Party → List Grade
open Config public

-- The channel (x , y) is the channel (s , r).
Same : (x y s r : Party) → Set
Same x y s r = (x ≡ s) × (y ≡ r)

-- Configurations are functions, so "the same but for one party and one
-- channel" is stated pointwise.
data QStep (C C' : Config) : Set where
  q-send : ∀ s r g L
         → loc C s ≡ send r g L
         → loc C' s ≡ L
         → (∀ x → x ≢ s → loc C' x ≡ loc C x)
         → que C' s r ≡ que C s r ++ (g ∷ [])
         → (∀ x y → ¬ Same x y s r → que C' x y ≡ que C x y)
         → QStep C C'
  q-recv : ∀ s r g L
         → loc C r ≡ recv s g L
         → loc C' r ≡ L
         → (∀ x → x ≢ r → loc C' x ≡ loc C x)
         → que C s r ≡ g ∷ que C' s r
         → (∀ x y → ¬ Same x y s r → que C' x y ≡ que C x y)
         → QStep C C'

-- Two configurations agree.
record _≈_ (C D : Config) : Set where
  constructor agree
  field
    loc≈ : ∀ x → loc C x ≡ loc D x
    que≈ : ∀ x y → que C x y ≡ que D x y

----------------------------------------------------------------------
-- Reading a marked global type as a configuration.

-- A message in flight: only its receiver still has something to do.
fr : ∀ {p r : Party} → Dec (p ≡ r) → Party → Grade → Local → Local
fr (yes _) s g L = recv s g L
fr (no _)  s g L = L

localOf : Party → AState → Local
localOf p end                  = end
localOf p (msg s r g A)        = proj-msg (role p s r) g (localOf p A)
localOf p (flt s r g A)        = fr (p ≟ r) s g (localOf p A)
localOf p (choice s r g G₁ G₂) = proj p (choice s r g G₁ G₂)

onCh : ∀ {x y s r : Party} → Dec (x ≡ s) → Dec (y ≡ r) → Grade → List Grade → List Grade
onCh (yes _) (yes _) g q = g ∷ q
onCh (yes _) (no _)  g q = q
onCh (no _)  (yes _) g q = q
onCh (no _)  (no _)  g q = q

queueOf : (x y : Party) → AState → List Grade
queueOf x y end                = []
queueOf x y (msg _ _ _ A)      = queueOf x y A
queueOf x y (flt s r g A)      = onCh (x ≟ s) (y ≟ r) g (queueOf x y A)
queueOf x y (choice _ _ _ _ _) = []

cfg : AState → Config
cfg A = config (λ p → localOf p A) (λ x y → queueOf x y A)

-- Unfolding: with nothing in flight the local types are the projections.
localOf-emb : ∀ p G → localOf p (emb G) ≡ proj p G
localOf-emb p end                  = refl
localOf-emb p (msg s r g G)        = cong (proj-msg (role p s r) g) (localOf-emb p G)
localOf-emb p (choice s r g G₁ G₂) = refl

queueOf-emb : ∀ x y G → queueOf x y (emb G) ≡ []
queueOf-emb x y end                = refl
queueOf-emb x y (msg _ _ _ G)      = queueOf-emb x y G
queueOf-emb x y (choice _ _ _ _ _) = refl

----------------------------------------------------------------------
-- The invariant of reachable states.

-- No message in flight in A was sent by x or by y.
Clear : (x y : Party) → AState → Set
Clear x y end                = ⊤
Clear x y (msg _ _ _ A)      = Clear x y A
Clear x y (flt s _ _ A)      = (s ≢ x) × (s ≢ y) × Clear x y A
Clear x y (choice _ _ _ _ _) = ⊤

Sound : AState → Set
Sound end                = ⊤
Sound (msg s r g A)      = (s ≢ r) × Clear s r A × Sound A
Sound (flt s r g A)      = Sound A
Sound (choice _ _ _ _ _) = ⊤

clear-emb : ∀ x y G → Clear x y (emb G)
clear-emb x y end                = tt
clear-emb x y (msg _ _ _ G)      = clear-emb x y G
clear-emb x y (choice _ _ _ _ _) = tt

-- Ledger AQ-1.
sound-emb : ∀ {G} → WellFormed G → Sound (emb G)
sound-emb end            = tt
sound-emb (msg {s} {r} {g} {G} ne wf) = ne , (clear-emb s r G , sound-emb wf)
sound-emb (choice _ _ _) = tt

clear-step : ∀ {p A B x y} → AStep p A B → p ≢ x → p ≢ y → Clear x y A → Clear x y B
clear-step send              px py c             = px , (py , c)
clear-step recv              px py (_ , (_ , c)) = c
clear-step (under-msg _ _ a) px py c             = clear-step a px py c
clear-step (under-flt _ a)   px py (m , (n , c)) = m , (n , clear-step a px py c)

-- Ledger AQ-1.
sound-step : ∀ {p A B} → AStep p A B → Sound A → Sound B
sound-step send              (_ , (_ , so))  = so
sound-step recv              so              = so
sound-step (under-msg m n a) (ne , (c , so)) = ne , (clear-step a m n c , sound-step a so)
sound-step (under-flt _ a)   so              = sound-step a so

----------------------------------------------------------------------
-- Small facts about the readings.

absurdq : {X : Set} → ⊥ → X
absurdq ()

pm-skip : ∀ {p s r} (ρ : Role p s r) g L → p ≢ s → p ≢ r → proj-msg ρ g L ≡ L
pm-skip (sender e)     g L m n = absurdq (m e)
pm-skip (receiver _ e) g L m n = absurdq (n e)
pm-skip (outside _ _)  g L m n = refl

pm-sender : ∀ {s r} (ρ : Role s s r) g L → proj-msg ρ g L ≡ send r g L
pm-sender (sender _)      g L = refl
pm-sender (receiver ne _) g L = absurdq (ne refl)
pm-sender (outside ne _)  g L = absurdq (ne refl)

fr-skip : ∀ {p r : Party} (d : Dec (p ≡ r)) s g L → p ≢ r → fr d s g L ≡ L
fr-skip (yes e) s g L n = absurdq (n e)
fr-skip (no _)  s g L n = refl

fr-hit : ∀ {r : Party} (d : Dec (r ≡ r)) s g L → fr d s g L ≡ recv s g L
fr-hit (yes _) s g L = refl
fr-hit (no n)  s g L = absurdq (n refl)

-- For a party other than the sender, an unsent message and the same
-- message in flight read alike.
pm-fr : ∀ {x s r : Party} (ρ : Role x s r) (d : Dec (x ≡ r)) g L → x ≢ s
      → fr d s g L ≡ proj-msg ρ g L
pm-fr (sender e)     d       g L m = absurdq (m e)
pm-fr (receiver _ _) (yes _) g L m = refl
pm-fr (receiver _ e) (no n)  g L m = absurdq (n e)
pm-fr (outside _ n)  (yes e) g L m = absurdq (n e)
pm-fr (outside _ _)  (no _)  g L m = refl

onCh-hit : ∀ {s r : Party} (d : Dec (s ≡ s)) (d' : Dec (r ≡ r)) g q → onCh d d' g q ≡ g ∷ q
onCh-hit (yes _) (yes _) g q = refl
onCh-hit (yes _) (no n)  g q = absurdq (n refl)
onCh-hit (no n)  (yes _) g q = absurdq (n refl)
onCh-hit (no n)  (no _)  g q = absurdq (n refl)

onCh-miss : ∀ {x y s r : Party} (d : Dec (x ≡ s)) (d' : Dec (y ≡ r)) g q → ¬ Same x y s r
          → onCh d d' g q ≡ q
onCh-miss (yes e) (yes e') g q n = absurdq (n (e , e'))
onCh-miss (yes _) (no _)   g q n = refl
onCh-miss (no _)  (yes _)  g q n = refl
onCh-miss (no _)  (no _)   g q n = refl

onCh-snoc : ∀ {x y s r : Party} (d : Dec (x ≡ s)) (d' : Dec (y ≡ r)) g q h
          → onCh d d' g (q ++ (h ∷ [])) ≡ onCh d d' g q ++ (h ∷ [])
onCh-snoc (yes _) (yes _) g q h = refl
onCh-snoc (yes _) (no _)  g q h = refl
onCh-snoc (no _)  (yes _) g q h = refl
onCh-snoc (no _)  (no _)  g q h = refl

-- Nothing in flight from x: every queue out of x is empty.
clear-queue : ∀ x y z A → Clear x y A → queueOf x z A ≡ []
clear-queue x y z end                _             = refl
clear-queue x y z (msg _ _ _ A)      c             = clear-queue x y z A c
clear-queue x y z (flt s r g A)      (m , (_ , c)) =
  trans (onCh-miss (x ≟ s) (z ≟ r) g (queueOf x z A) (λ e → m (sym (fst e))))
        (clear-queue x y z A c)
clear-queue x y z (choice _ _ _ _ _) _             = refl

----------------------------------------------------------------------
-- What a step does to the configuration.

record SendEff (s r : Party) (g : Grade) (A B : AState) : Set where
  constructor send-eff
  field
    loc-act   : localOf s A ≡ send r g (localOf s B)
    loc-other : ∀ x → x ≢ s → localOf x B ≡ localOf x A
    que-act   : queueOf s r B ≡ queueOf s r A ++ (g ∷ [])
    que-other : ∀ x y → ¬ Same x y s r → queueOf x y B ≡ queueOf x y A

record RecvEff (s r : Party) (g : Grade) (A B : AState) : Set where
  constructor recv-eff
  field
    loc-act   : localOf r A ≡ recv s g (localOf r B)
    loc-other : ∀ x → x ≢ r → localOf x B ≡ localOf x A
    que-act   : queueOf s r A ≡ g ∷ queueOf s r B
    que-other : ∀ x y → ¬ Same x y s r → queueOf x y B ≡ queueOf x y A

data Eff (p : Party) (A B : AState) : Set where
  sent : ∀ {r g} → SendEff p r g A B → Eff p A B
  rcvd : ∀ {s g} → RecvEff s p g A B → Eff p A B

-- Lifting an effect under an unsent interaction the actor is outside of.
send-under-msg : ∀ {p r g A B} s' r' g' → p ≢ s' → p ≢ r'
               → SendEff p r g A B → SendEff p r g (msg s' r' g' A) (msg s' r' g' B)
send-under-msg {p} {A = A} {B} s' r' g' m n (send-eff la lo qa qo) =
  send-eff
    (trans (pm-skip (role p s' r') g' (localOf p A) m n)
           (trans la (cong (send _ _) (sym (pm-skip (role p s' r') g' (localOf p B) m n)))))
    (λ x ne → cong (proj-msg (role x s' r') g') (lo x ne))
    qa qo

recv-under-msg : ∀ {p s g A B} s' r' g' → p ≢ s' → p ≢ r'
               → RecvEff s p g A B → RecvEff s p g (msg s' r' g' A) (msg s' r' g' B)
recv-under-msg {p} {A = A} {B} s' r' g' m n (recv-eff la lo qa qo) =
  recv-eff
    (trans (pm-skip (role p s' r') g' (localOf p A) m n)
           (trans la (cong (recv _ _) (sym (pm-skip (role p s' r') g' (localOf p B) m n)))))
    (λ x ne → cong (proj-msg (role x s' r') g') (lo x ne))
    qa qo

-- Under a message in flight whose receiver the actor is not.
send-under-flt : ∀ {p r g A B} s' r' g' → p ≢ r'
               → SendEff p r g A B → SendEff p r g (flt s' r' g' A) (flt s' r' g' B)
send-under-flt {p} {r} {g} {A} {B} s' r' g' n (send-eff la lo qa qo) =
  send-eff
    (trans (fr-skip (p ≟ r') s' g' (localOf p A) n)
           (trans la (cong (send _ _) (sym (fr-skip (p ≟ r') s' g' (localOf p B) n)))))
    (λ x ne → cong (fr (x ≟ r') s' g') (lo x ne))
    (trans (cong (onCh (p ≟ s') (r ≟ r') g') qa)
           (onCh-snoc (p ≟ s') (r ≟ r') g' (queueOf p r A) g))
    (λ x y ne → cong (onCh (x ≟ s') (y ≟ r') g') (qo x y ne))

recv-under-flt : ∀ {p s g A B} s' r' g' → p ≢ r'
               → RecvEff s p g A B → RecvEff s p g (flt s' r' g' A) (flt s' r' g' B)
recv-under-flt {p} {s} {g} {A} {B} s' r' g' n (recv-eff la lo qa qo) =
  recv-eff
    (trans (fr-skip (p ≟ r') s' g' (localOf p A) n)
           (trans la (cong (recv _ _) (sym (fr-skip (p ≟ r') s' g' (localOf p B) n)))))
    (λ x ne → cong (fr (x ≟ r') s' g') (lo x ne))
    (trans (onCh-miss (s ≟ s') (p ≟ r') g' (queueOf s p A) (λ e → n (snd e)))
           (trans qa (cong (g ∷_) (sym (onCh-miss (s ≟ s') (p ≟ r') g' (queueOf s p B) (λ e → n (snd e)))))))
    (λ x y ne → cong (onCh (x ≟ s') (y ≟ r') g') (qo x y ne))

-- Ledger AQ-2.
eff : ∀ {p A B} → AStep p A B → Sound A → Eff p A B
eff (send {s} {r} {g} {A}) (ne , (c , _)) =
  sent (send-eff
    (trans (pm-sender (role s s r) g (localOf s A))
           (cong (send r g) (sym (fr-skip (s ≟ r) s g (localOf s A) ne))))
    (λ x n → pm-fr (role x s r) (x ≟ r) g (localOf x A) n)
    (trans (onCh-hit (s ≟ s) (r ≟ r) g (queueOf s r A))
           (trans (cong (λ q → g ∷ q) (clear-queue s r r A c))
                  (sym (cong (_++ (g ∷ [])) (clear-queue s r r A c)))))
    (λ x y n → onCh-miss (x ≟ s) (y ≟ r) g (queueOf x y A) n))
eff (recv {s} {r} {g} {A}) so =
  rcvd (recv-eff
    (fr-hit (r ≟ r) s g (localOf r A))
    (λ x n → sym (fr-skip (x ≟ r) s g (localOf x A) n))
    (onCh-hit (s ≟ s) (r ≟ r) g (queueOf s r A))
    (λ x y n → sym (onCh-miss (x ≟ s) (y ≟ r) g (queueOf x y A) n)))
eff (under-msg {s = s'} {r'} {g'} m n a) (_ , (_ , so)) with eff a so
... | sent e = sent (send-under-msg s' r' g' m n e)
... | rcvd e = rcvd (recv-under-msg s' r' g' m n e)
eff (under-flt {s = s'} {r'} {g'} n a) so with eff a so
... | sent e = sent (send-under-flt s' r' g' n e)
... | rcvd e = rcvd (recv-under-flt s' r' g' n e)

-- Every step of the marked global type is a step of the queue semantics.
-- Ledger AQ-2.
forward : ∀ {p A B} → AStep p A B → Sound A → QStep (cfg A) (cfg B)
forward {p} {A} {B} a so with eff a so
... | sent {r} {g} (send-eff la lo qa qo) = q-send p r g (localOf p B) la refl lo qa qo
... | rcvd {s} {g} (recv-eff la lo qa qo) = q-recv s p g (localOf p B) la refl lo qa qo

----------------------------------------------------------------------
-- The other direction, on choice-free states.

peer : Local → Party
peer end              = zero
peer (send q _ _)     = q
peer (recv q _ _)     = q
peer (select q _ _ _) = q
peer (branch q _ _ _) = q

lab : Local → Grade
lab end              = 𝟙
lab (send _ g _)     = g
lab (recv _ g _)     = g
lab (select _ g _ _) = g
lab (branch _ g _ _) = g

rest : Local → Local
rest end              = end
rest (send _ _ L)     = L
rest (recv _ _ L)     = L
rest (select _ _ L _) = L
rest (branch _ _ L _) = L

tl : List Grade → List Grade
tl []      = []
tl (_ ∷ q) = q

nil≢cons : ∀ {h : Grade} {q} → [] ≡ h ∷ q → ⊥
nil≢cons ()

send≢recv : ∀ {r g L s h M} → send r g L ≡ recv s h M → ⊥
send≢recv ()

-- A party whose local type is headed by a send can send.
se-msg : ∀ {s s' r' g' A r g L} (ρ : Role s s' r')
       → proj-msg ρ g' (localOf s A) ≡ send r g L
       → (localOf s A ≡ send r g L → Σ AState (AStep s A))
       → Σ AState (AStep s (msg s' r' g' A))
se-msg {A = A} {r} {g} {L} (sender e) q ih =
  subst (λ z → Σ AState (AStep z (msg _ _ _ A))) (sym e) (_ , send)
se-msg (receiver _ _) () ih
se-msg (outside m n)  q  ih with ih q
... | B , a = _ , under-msg m n a

se-flt : ∀ {s s' r' g' A r g L} (d : Dec (s ≡ r'))
       → fr d s' g' (localOf s A) ≡ send r g L
       → (localOf s A ≡ send r g L → Σ AState (AStep s A))
       → Σ AState (AStep s (flt s' r' g' A))
se-flt (yes _) () ih
se-flt (no n)  q  ih with ih q
... | B , a = _ , under-flt n a

-- Ledger AQ-3.
send-enabled : ∀ A {s r g L} → ChoiceFreeₐ A → localOf s A ≡ send r g L → Σ AState (AStep s A)
send-enabled end                    cf ()
send-enabled (msg s' r' g' A)   {s} cf q = se-msg (role s s' r') q (send-enabled A cf)
send-enabled (flt s' r' g' A)   {s} cf q = se-flt (s ≟ r') q (send-enabled A cf)
send-enabled (choice _ _ _ _ _)     () q

-- A party whose local type is headed by a receive, with a message waiting
-- in that queue, can receive.
re-msg : ∀ {r s' r' g' A s g L h q} (ρ : Role r s' r')
       → proj-msg ρ g' (localOf r A) ≡ recv s g L
       → queueOf s r A ≡ h ∷ q
       → Clear s' r' A
       → (localOf r A ≡ recv s g L → queueOf s r A ≡ h ∷ q → Σ AState (AStep r A))
       → Σ AState (AStep r (msg s' r' g' A))
re-msg (sender _) () qq c ih
re-msg {r} {s'} {r'} {A = A} (receiver _ _) lq qq c ih =
  absurdq (nil≢cons (trans (sym (subst (λ z → queueOf z r A ≡ []) (cong peer lq)
                                       (clear-queue s' r' r A c))) qq))
re-msg (outside m n) lq qq c ih with ih lq qq
... | B , a = _ , under-msg m n a

re-flt : ∀ {r s' r' g' A s g L h q} (d : Dec (r ≡ r'))
       → fr d s' g' (localOf r A) ≡ recv s g L
       → onCh (s ≟ s') (r ≟ r') g' (queueOf s r A) ≡ h ∷ q
       → (localOf r A ≡ recv s g L → queueOf s r A ≡ h ∷ q → Σ AState (AStep r A))
       → Σ AState (AStep r (flt s' r' g' A))
re-flt {A = A} (yes e) lq qq ih =
  subst (λ z → Σ AState (AStep z (flt _ _ _ A))) (sym e) (_ , recv)
re-flt {r} {s'} {r'} {g'} {A} {s} (no n) lq qq ih
  with ih lq (trans (sym (onCh-miss (s ≟ s') (r ≟ r') g' (queueOf s r A) (λ e → n (snd e)))) qq)
... | B , a = _ , under-flt n a

-- Ledger AQ-3.
recv-enabled : ∀ A {s r g L h q} → ChoiceFreeₐ A → Sound A
             → localOf r A ≡ recv s g L → queueOf s r A ≡ h ∷ q → Σ AState (AStep r A)
recv-enabled end                          cf so () qq
recv-enabled (msg s' r' g' A) {r = r}     cf (_ , (c , so)) lq qq =
  re-msg (role r s' r') lq qq c (recv-enabled A cf so)
recv-enabled (flt s' r' g' A) {r = r}     cf so lq qq =
  re-flt (r ≟ r') lq qq (recv-enabled A cf so)
recv-enabled (choice _ _ _ _ _)           () so lq qq

-- Every queue step out of the configuration of a sound, choice-free state
-- is a step of the marked global type, to a state with that configuration.
back-send : ∀ {A B C' s r g L} → SendEff s r g A B
          → loc C' s ≡ L
          → localOf s A ≡ send r g L
          → (∀ x → x ≢ s → loc C' x ≡ localOf x A)
          → que C' s r ≡ queueOf s r A ++ (g ∷ [])
          → (∀ x y → ¬ Same x y s r → que C' x y ≡ queueOf x y A)
          → C' ≈ cfg B
back-send {A} {B} {C'} {s} {r} {g} {L} (send-eff la lo qa qo) l' lq others q' qothers =
  agree locs ques
  where
  at-s : loc C' s ≡ localOf s B
  at-s = trans l' (cong rest (trans (sym lq) la))
  loc-dec : ∀ x → Dec (x ≡ s) → loc C' x ≡ localOf x B
  loc-dec x (yes e) = subst (λ z → loc C' z ≡ localOf z B) (sym e) at-s
  loc-dec x (no n)  = trans (others x n) (sym (lo x n))
  locs : ∀ x → loc C' x ≡ localOf x B
  locs x = loc-dec x (x ≟ s)
  at-sr : que C' s r ≡ queueOf s r B
  at-sr = trans q' (sym qa)
  que-dec : ∀ x y → Dec (x ≡ s) → Dec (y ≡ r) → que C' x y ≡ queueOf x y B
  que-dec x y (yes e) (yes e') =
    subst (λ z → que C' z y ≡ queueOf z y B) (sym e)
          (subst (λ z → que C' s z ≡ queueOf s z B) (sym e') at-sr)
  que-dec x y (yes _) (no n)   = trans (qothers x y (λ e → n (snd e))) (sym (qo x y (λ e → n (snd e))))
  que-dec x y (no n)  (yes _)  = trans (qothers x y (λ e → n (fst e))) (sym (qo x y (λ e → n (fst e))))
  que-dec x y (no n)  (no _)   = trans (qothers x y (λ e → n (fst e))) (sym (qo x y (λ e → n (fst e))))
  ques : ∀ x y → que C' x y ≡ queueOf x y B
  ques x y = que-dec x y (x ≟ s) (y ≟ r)

back-recv : ∀ {A B C' s r g L} → RecvEff s r g A B
          → loc C' r ≡ L
          → localOf r A ≡ recv s g L
          → (∀ x → x ≢ r → loc C' x ≡ localOf x A)
          → queueOf s r A ≡ g ∷ que C' s r
          → (∀ x y → ¬ Same x y s r → que C' x y ≡ queueOf x y A)
          → C' ≈ cfg B
back-recv {A} {B} {C'} {s} {r} {g} {L} (recv-eff la lo qa qo) l' lq others q' qothers =
  agree locs ques
  where
  at-r : loc C' r ≡ localOf r B
  at-r = trans l' (cong rest (trans (sym lq) la))
  loc-dec : ∀ x → Dec (x ≡ r) → loc C' x ≡ localOf x B
  loc-dec x (yes e) = subst (λ z → loc C' z ≡ localOf z B) (sym e) at-r
  loc-dec x (no n)  = trans (others x n) (sym (lo x n))
  locs : ∀ x → loc C' x ≡ localOf x B
  locs x = loc-dec x (x ≟ r)
  at-sr : que C' s r ≡ queueOf s r B
  at-sr = cong tl (trans (sym q') qa)
  que-dec : ∀ x y → Dec (x ≡ s) → Dec (y ≡ r) → que C' x y ≡ queueOf x y B
  que-dec x y (yes e) (yes e') =
    subst (λ z → que C' z y ≡ queueOf z y B) (sym e)
          (subst (λ z → que C' s z ≡ queueOf s z B) (sym e') at-sr)
  que-dec x y (yes _) (no n)   = trans (qothers x y (λ e → n (snd e))) (sym (qo x y (λ e → n (snd e))))
  que-dec x y (no n)  (yes _)  = trans (qothers x y (λ e → n (fst e))) (sym (qo x y (λ e → n (fst e))))
  que-dec x y (no n)  (no _)   = trans (qothers x y (λ e → n (fst e))) (sym (qo x y (λ e → n (fst e))))
  ques : ∀ x y → que C' x y ≡ queueOf x y B
  ques x y = que-dec x y (x ≟ s) (y ≟ r)

Matched : AState → Config → Set
Matched A C' = Σ Party (λ p → Σ AState (λ B → AStep p A B × (C' ≈ cfg B)))

-- The effect of the step found is the effect the queue step asked for.
as-send : ∀ {s A B r g L} → Eff s A B → localOf s A ≡ send r g L → SendEff s r g A B
as-send {s} {A} {B} {r} {g} (sent {r'} {g'} e) lq =
  subst (λ z → SendEff s z g A B) (sym (cong peer (trans (sym lq) (SendEff.loc-act e))))
        (subst (λ z → SendEff s r' z A B) (sym (cong lab (trans (sym lq) (SendEff.loc-act e)))) e)
as-send (rcvd e) lq = absurdq (send≢recv (trans (sym lq) (RecvEff.loc-act e)))

as-recv : ∀ {r A B s g L} → Eff r A B → localOf r A ≡ recv s g L → RecvEff s r g A B
as-recv {r} {A} {B} {s} {g} (rcvd {s'} {g'} e) lq =
  subst (λ z → RecvEff z r g A B) (sym (cong peer (trans (sym lq) (RecvEff.loc-act e))))
        (subst (λ z → RecvEff s' r z A B) (sym (cong lab (trans (sym lq) (RecvEff.loc-act e)))) e)
as-recv (sent e) lq = absurdq (send≢recv (trans (sym (SendEff.loc-act e)) lq))

-- Ledger AQ-4.
backward : ∀ A {C'} → ChoiceFreeₐ A → Sound A → QStep (cfg A) C' → Matched A C'
backward A cf so (q-send s r g L lq l' others q' qothers) with send-enabled A cf lq
... | B , a = s , (B , (a , back-send (as-send (eff a so) lq) l' lq others q' qothers))
backward A cf so (q-recv s r g L lq l' others q' qothers) with recv-enabled A cf so lq q'
... | B , a = r , (B , (a , back-recv (as-recv (eff a so) lq) l' lq others q' qothers))

----------------------------------------------------------------------
-- Where the correspondence stops: an unresolved choice.
--
-- In `0 → 1 chooses { 2 → 3 | 2 → 3 }` party 2 is told nothing and has the
-- same local type in both branches, `send 3`.  The queue semantics lets it
-- send at once; `AStep` has no rule under a choice.
-- Ledger AQ-5.
gap : AState
gap = choice 0 1 𝟙 (msg 2 3 𝟙 end) (msg 2 3 𝟙 end)

-- Ledger AQ-5.
gap-ready : localOf 2 gap ≡ send 3 𝟙 end
gap-ready = refl

-- Ledger AQ-5.
gap-stuck : ∀ {p B} → ¬ AStep p gap B
gap-stuck a = inv a

-- So `backward` needs its choice-free hypothesis: the queue step of party
-- 2 out of `cfg gap` is matched by no `AStep`.
gap-loc : ∀ {x} → Dec (x ≡ 2) → Party → Local
gap-loc (yes _) x = end
gap-loc (no _)  x = localOf x gap

gap-que : ∀ {x y} → Dec (x ≡ 2) → Dec (y ≡ 3) → List Grade
gap-que (yes _) (yes _) = 𝟙 ∷ []
gap-que (yes _) (no _)  = []
gap-que (no _)  (yes _) = []
gap-que (no _)  (no _)  = []

gap-next : Config
gap-next = config (λ x → gap-loc (x ≟ 2) x) (λ x y → gap-que (x ≟ 2) (y ≟ 3))

gap-loc-other : ∀ {x} (d : Dec (x ≡ 2)) → x ≢ 2 → gap-loc d x ≡ localOf x gap
gap-loc-other (yes e) n = absurdq (n e)
gap-loc-other (no _)  n = refl

gap-que-other : ∀ {x y} (d : Dec (x ≡ 2)) (d' : Dec (y ≡ 3)) → ¬ Same x y 2 3 → gap-que d d' ≡ []
gap-que-other (yes e) (yes e') n = absurdq (n (e , e'))
gap-que-other (yes _) (no _)   n = refl
gap-que-other (no _)  (yes _)  n = refl
gap-que-other (no _)  (no _)   n = refl

-- Ledger AQ-5.
gap-qstep : QStep (cfg gap) gap-next
gap-qstep = q-send 2 3 𝟙 end refl refl
                   (λ x n → gap-loc-other (x ≟ 2) n)
                   refl
                   (λ x y n → gap-que-other (x ≟ 2) (y ≟ 3) n)

-- Ledger AQ-5.
choice-gap : ¬ (∀ A {C'} → Sound A → QStep (cfg A) C' → Matched A C')
choice-gap f with f gap tt gap-qstep
... | p , (B , (a , _)) = gap-stuck a
