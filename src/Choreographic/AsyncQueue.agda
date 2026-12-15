{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- Queues as data (ladder increment I3b; pre-registered in
-- docs/pre-registration-addendum-2026-12-15.adoc).  Ledger Y-9 to Y-13.
--
-- An asynchronous cut (Async.agda) covers both branches of every choice; a
-- run picks one.  Along a run, the log of the ordered channel (s, r) lists
-- the interactions from s to r in the cut, each delivered or in flight with
-- its grade.  From that log:
--
--   fifo           every channel into a causal cut's party is delivered*
--                  then in-flight*: no message overtakes another (Y-9)
--   channel-split  sent ≡ received ++ queue on every channel: every receive
--                  has its send, in order, and the queue is the in-flight
--                  suffix of what was sent (Y-10)
--   PrefixGap      a cut is a prefix of the global type, so a family of
--                  local cuts that runs two independent interactions out of
--                  the global order is not the projection of any cut; it is
--                  after the two are swapped (Y-13)
--   noqueue-*      a cut is settled exactly when every queue is empty, and
--                  there Y-2 is K-1 at the completion (Y-11)
--   ChargeForced   the in-flight charging rule is the only one of the three
--                  readings that satisfies Y-2 (Y-12)
open import ResourceAlgebra.Core

module Choreographic.AsyncQueue (R : ResourceAlgebra) where

open import ResourceAlgebra.Prelude
open import Choreographic.Party
open import Choreographic.Global     R
open import Choreographic.Local      R
open import Choreographic.Projection R
open import Choreographic.Async      R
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
-- Runs: one branch at each choice inside the cut.
data Run : ∀ {G} → ACut G → Set where
  stop      : ∀ {G} → Run (stop {G})
  dlv-msg   : ∀ {s r g G} {c : ACut G} → Run c → Run (dlv-msg {s} {r} {g} c)
  flt-msg   : ∀ {s r g G} {c : ACut G} → Run c → Run (flt-msg {s} {r} {g} c)
  dlv-left  : ∀ {s r g G₁ G₂} {c₁ : ACut G₁} {c₂ : ACut G₂} → Run c₁ → Run (dlv-choice {s} {r} {g} c₁ c₂)
  dlv-right : ∀ {s r g G₁ G₂} {c₁ : ACut G₁} {c₂ : ACut G₂} → Run c₂ → Run (dlv-choice {s} {r} {g} c₁ c₂)
  flt-left  : ∀ {s r g G₁ G₂} {c₁ : ACut G₁} {c₂ : ACut G₂} → Run c₁ → Run (flt-choice {s} {r} {g} c₁ c₂)
  flt-right : ∀ {s r g G₁ G₂} {c₁ : ACut G₁} {c₂ : ACut G₂} → Run c₂ → Run (flt-choice {s} {r} {g} c₁ c₂)

-- One interaction on a channel: delivered or in flight, with its grade.
data Ev : Set where
  dlv : Grade → Ev
  flt : Grade → Ev

-- Record an interaction x → y on the channel (s, r) if it is that channel.
onChan : (s r x y : Party) → Ev → List Ev → List Ev
onChan s r x y e es with x ≟ s | y ≟ r
... | yes _ | yes _ = e ∷ es
... | yes _ | no  _ = es
... | no  _ | _     = es

-- The log of channel (s, r) along a run, in protocol order.
log : (s r : Party) → ∀ {G} {κ : ACut G} → Run κ → List Ev
log s r stop                              = []
log s r (dlv-msg   {x} {y} {g} π)         = onChan s r x y (dlv g) (log s r π)
log s r (flt-msg   {x} {y} {g} π)         = onChan s r x y (flt g) (log s r π)
log s r (dlv-left  {x} {y} {g} π)         = onChan s r x y (dlv g) (log s r π)
log s r (dlv-right {x} {y} {g} π)         = onChan s r x y (dlv g) (log s r π)
log s r (flt-left  {x} {y} {g} π)         = onChan s r x y (flt g) (log s r π)
log s r (flt-right {x} {y} {g} π)         = onChan s r x y (flt g) (log s r π)

-- Queues as data.
sent received queue : List Ev → List Grade
sent []            = []
sent (dlv g ∷ es)  = g ∷ sent es
sent (flt g ∷ es)  = g ∷ sent es
received []           = []
received (dlv g ∷ es) = g ∷ received es
received (flt _ ∷ es) = received es
queue []           = []
queue (dlv _ ∷ es) = queue es
queue (flt g ∷ es) = g ∷ queue es

-- Everything in flight.
data AllFlt : List Ev → Set where
  all-[]  : AllFlt []
  all-flt : ∀ {g es} → AllFlt es → AllFlt (flt g ∷ es)

-- delivered* then in-flight*.
data FIFO : List Ev → Set where
  fifo-[]  : FIFO []
  fifo-dlv : ∀ {g es} → FIFO es → FIFO (dlv g ∷ es)
  fifo-flt : ∀ {g es} → AllFlt es → FIFO (flt g ∷ es)

----------------------------------------------------------------------
-- Channel bookkeeping.

onChan-skip : ∀ s r x y e es → y ≢ r → onChan s r x y e es ≡ es
onChan-skip s r x y e es ne with x ≟ s | y ≟ r
... | yes _ | yes q = ⊥-elim (ne q)
... | yes _ | no  _ = refl
... | no  _ | _     = refl

onChan-dlv : ∀ s r x y g {es} → FIFO es → FIFO (onChan s r x y (dlv g) es)
onChan-dlv s r x y g f with x ≟ s | y ≟ r
... | yes _ | yes _ = fifo-dlv f
... | yes _ | no  _ = f
... | no  _ | _     = f

onChan-flt : ∀ s r x y g {es} → (y ≡ r → AllFlt es) → FIFO es → FIFO (onChan s r x y (flt g) es)
onChan-flt s r x y g a f with x ≟ s | y ≟ r
... | yes _ | yes q = fifo-flt (a q)
... | yes _ | no  _ = f
... | no  _ | _     = f

onChan-allflt : ∀ s r x y g {es} → AllFlt es → AllFlt (onChan s r x y (flt g) es)
onChan-allflt s r x y g a with x ≟ s | y ≟ r
... | yes _ | yes _ = all-flt a
... | yes _ | no  _ = a
... | no  _ | _     = a

-- A restriction is empty only at the empty cut.
restrict-end : ∀ {L} (k : LCut L) → L ↾ₗ k ≡ end → k ≡ stop
restrict-end stop                _  = refl
restrict-end (cont-send _)       ()
restrict-end (cont-recv _)       ()
restrict-end (cont-select _ _)   ()
restrict-end (cont-branch _ _)   ()

----------------------------------------------------------------------
-- A quiet party receives nothing along any run.  At a choice it is outside
-- of, its local cut shows the left branch only; plain merge (AConsistent)
-- carries quietness to the right branch.

module _ (r : Party) where

  quiet-dlv-msg : ∀ {x y g L} (ρ : Role r x y) (k : LCut L)
                → cutproj-msg {g = g} ρ k ≡ stop → (r ≢ y) × (k ≡ stop)
  quiet-dlv-msg (sender _)     k ()
  quiet-dlv-msg (receiver _ _) k ()
  quiet-dlv-msg (outside _ ne) k q = ne , q

  quiet-flt-msg : ∀ {x y g L} (ρ : Role r x y) (k : LCut L)
                → fltproj-msg {g = g} ρ k ≡ stop → (r ≡ y → k ≡ stop) → k ≡ stop
  quiet-flt-msg (sender _)     k ()
  quiet-flt-msg (receiver _ e) k _ w = w e
  quiet-flt-msg (outside _ _)  k q _ = q

  -- Plain merge on views carries an empty left view to the right.
  merge-quiet : ∀ {G₁ G₂} (c₁ : ACut G₁) (c₂ : ACut G₂)
              → aview r G₁ c₁ ≡ aview r G₂ c₂ → Quiet r c₁ → Quiet r c₂
  merge-quiet {G₁} c₁ c₂ m q =
    restrict-end (acutproj r c₂) (trans (sym m) (cong (λ k → proj r G₁ ↾ₗ k) q))

  quiet-dlv-choice : ∀ {x y g G₁ G₂} (ρ : Role r x y) (c₁ : ACut G₁) (c₂ : ACut G₂)
                   → cutproj-choice {g = g} ρ (acutproj r c₁) (acutproj r c₂) ≡ stop
                   → AMerge r ρ c₁ c₂
                   → (r ≢ y) × Quiet r c₁ × Quiet r c₂
  quiet-dlv-choice (sender _)     c₁ c₂ () _
  quiet-dlv-choice (receiver _ _) c₁ c₂ () _
  quiet-dlv-choice (outside _ ne) c₁ c₂ q  m = ne , q , merge-quiet c₁ c₂ m q

  quiet-flt-choice : ∀ {x y g G₁ G₂} (ρ : Role r x y) (c₁ : ACut G₁) (c₂ : ACut G₂)
                   → fltproj-choice {g = g} ρ (acutproj r c₁) (acutproj r c₂) ≡ stop
                   → AMerge r ρ c₁ c₂
                   → (r ≡ y → Quiet r c₁) → (r ≡ y → Quiet r c₂)
                   → Quiet r c₁ × Quiet r c₂
  quiet-flt-choice (sender _)     c₁ c₂ () _ _  _
  quiet-flt-choice (receiver _ e) c₁ c₂ _  _ w₁ w₂ = w₁ e , w₂ e
  quiet-flt-choice (outside _ _)  c₁ c₂ q  m _  _  = q , merge-quiet c₁ c₂ m q

  quiet-log : ∀ s {G} (κ : ACut G) → Causal κ → AConsistent r κ → Quiet r κ
            → (π : Run κ) → AllFlt (log s r π)
  quiet-log s .stop _ _ _ stop = all-[]
  quiet-log s .(dlv-msg _) a k q (dlv-msg {x} {y} {g} {c = c} π) =
    subst AllFlt (sym (onChan-skip s r x y (dlv g) (log s r π) (λ e → fst h (sym e))))
          (quiet-log s c (causal-inv a) (aconsistent-inv k) (snd h) π)
    where h = quiet-dlv-msg (role r x y) (acutproj r c) q
  quiet-log s .(flt-msg _) a k q (flt-msg {x} {y} {g} {c = c} π) =
    onChan-allflt s r x y g
      (quiet-log s c (fst (causal-inv a)) (aconsistent-inv k)
        (quiet-flt-msg (role r x y) (acutproj r c) q (quiet-at c (snd (causal-inv a)))) π)
  quiet-log s .(dlv-choice _ _) a k q (dlv-left {x} {y} {g} {c₁ = c₁} {c₂ = c₂} π) =
    subst AllFlt (sym (onChan-skip s r x y (dlv g) (log s r π) (λ e → fst h (sym e))))
          (quiet-log s c₁ (fst (causal-inv a)) (fst (aconsistent-inv k)) (fst (snd h)) π)
    where h = quiet-dlv-choice (role r x y) c₁ c₂ q (snd (snd (aconsistent-inv k)))
  quiet-log s .(dlv-choice _ _) a k q (dlv-right {x} {y} {g} {c₁ = c₁} {c₂ = c₂} π) =
    subst AllFlt (sym (onChan-skip s r x y (dlv g) (log s r π) (λ e → fst h (sym e))))
          (quiet-log s c₂ (snd (causal-inv a)) (fst (snd (aconsistent-inv k))) (snd (snd h)) π)
    where h = quiet-dlv-choice (role r x y) c₁ c₂ q (snd (snd (aconsistent-inv k)))
  quiet-log s .(flt-choice _ _) a k q (flt-left {x} {y} {g} {c₁ = c₁} {c₂ = c₂} π) =
    onChan-allflt s r x y g (quiet-log s c₁ (fst ca) (fst (aconsistent-inv k)) (fst qq) π)
    where ca = causal-inv a
          qq = quiet-flt-choice (role r x y) c₁ c₂ q (snd (snd (aconsistent-inv k)))
                 (quiet-at c₁ (fst (snd (snd ca)))) (quiet-at c₂ (snd (snd (snd ca))))
  quiet-log s .(flt-choice _ _) a k q (flt-right {x} {y} {g} {c₁ = c₁} {c₂ = c₂} π) =
    onChan-allflt s r x y g (quiet-log s c₂ (fst (snd ca)) (fst (snd (aconsistent-inv k))) (snd qq) π)
    where ca = causal-inv a
          qq = quiet-flt-choice (role r x y) c₁ c₂ q (snd (snd (aconsistent-inv k)))
                 (quiet-at c₁ (fst (snd (snd ca)))) (quiet-at c₂ (snd (snd (snd ca))))

----------------------------------------------------------------------
-- (Y-9) FIFO: for every causal cut consistent for r, along every run,
-- every channel into r is delivered* then in-flight*.

-- Ledger Y-9.
fifo : ∀ s r {G} (κ : ACut G) → Causal κ → AConsistent r κ → (π : Run κ) → FIFO (log s r π)
fifo s r .stop _ _ stop = fifo-[]
fifo s r .(dlv-msg _) a k (dlv-msg {x} {y} {g} {c = c} π) =
  onChan-dlv s r x y g (fifo s r c (causal-inv a) (aconsistent-inv k) π)
fifo s r .(flt-msg _) a k (flt-msg {x} {y} {g} {c = c} π) =
  onChan-flt s r x y g
    (λ e → quiet-log r s c (fst (causal-inv a)) (aconsistent-inv k) (quiet-at c (snd (causal-inv a)) (sym e)) π)
    (fifo s r c (fst (causal-inv a)) (aconsistent-inv k) π)
fifo s r .(dlv-choice _ _) a k (dlv-left {x} {y} {g} {c₁ = c₁} π) =
  onChan-dlv s r x y g (fifo s r c₁ (fst (causal-inv a)) (fst (aconsistent-inv k)) π)
fifo s r .(dlv-choice _ _) a k (dlv-right {x} {y} {g} {c₂ = c₂} π) =
  onChan-dlv s r x y g (fifo s r c₂ (snd (causal-inv a)) (fst (snd (aconsistent-inv k))) π)
fifo s r .(flt-choice _ _) a k (flt-left {x} {y} {g} {c₁ = c₁} π) =
  onChan-flt s r x y g
    (λ e → quiet-log r s c₁ (fst ca) (fst (aconsistent-inv k)) (quiet-at c₁ (fst (snd (snd ca))) (sym e)) π)
    (fifo s r c₁ (fst ca) (fst (aconsistent-inv k)) π)
  where ca = causal-inv a
fifo s r .(flt-choice _ _) a k (flt-right {x} {y} {g} {c₂ = c₂} π) =
  onChan-flt s r x y g
    (λ e → quiet-log r s c₂ (fst (snd ca)) (fst (snd (aconsistent-inv k))) (quiet-at c₂ (snd (snd (snd ca))) (sym e)) π)
    (fifo s r c₂ (fst (snd ca)) (fst (snd (aconsistent-inv k))) π)
  where ca = causal-inv a

----------------------------------------------------------------------
-- (Y-10) Receipts match sends, in order: sent ≡ received ++ queue.

allflt-received : ∀ {es} → AllFlt es → received es ≡ []
allflt-received all-[]      = refl
allflt-received (all-flt a) = allflt-received a

allflt-sent : ∀ {es} → AllFlt es → sent es ≡ queue es
allflt-sent all-[]              = refl
allflt-sent (all-flt {g} a)     = cong (g ∷_) (allflt-sent a)

-- Ledger Y-10.
fifo-split : ∀ {es} → FIFO es → sent es ≡ received es ++ queue es
fifo-split fifo-[]                    = refl
fifo-split (fifo-dlv {g} f)           = cong (g ∷_) (fifo-split f)
fifo-split (fifo-flt {g} {es} a)      =
  trans (cong (g ∷_) (allflt-sent a))
        (cong (λ xs → xs ++ (g ∷ queue es)) (sym (allflt-received a)))

-- Ledger Y-10.
channel-split : ∀ s r {G} (κ : ACut G) → Causal κ → AConsistent r κ → (π : Run κ)
              → sent (log s r π) ≡ received (log s r π) ++ queue (log s r π)
channel-split s r κ a k π = fifo-split (fifo s r κ a k π)

----------------------------------------------------------------------
-- (Y-13) The prefix model does not cover independent timelines.  In
-- 0 → 1 : a . 2 → 3 : b, let 2 have sent and 3 have received while 0 and 1
-- have done nothing.  Every receive has its send and every channel is FIFO,
-- but no asynchronous cut projects to it: every cut that reaches 2's send
-- passes 0's first.  Swapping the two independent interactions (Swap.agda)
-- makes it a cut.

module PrefixGap (a b : Grade) where

  G : Global
  G = msg 0 1 a (msg 2 3 b end)

  -- A cut whose first interaction 0 sends, and in which 0 has done nothing,
  -- is empty; so nobody else has acted.  Proved by matching one cut at a
  -- variable index (no constructor injectivity, so no
  -- UnsupportedIndexedMatch under --cubical-compatible).
  private
    First0 : Global → Set
    First0 end                = ⊥
    First0 (msg x _ _ _)      = 0 ≡ x
    First0 (choice _ _ _ _ _) = ⊥

    acted : ∀ {x y g L} (ρ : Role 0 x y) (k : LCut L) → 0 ≡ x → cutproj-msg {g = g} ρ k ≢ stop
    acted (sender _)      k _ ()
    acted (receiver ne _) k e _ = ne e
    acted (outside ne _)  k e _ = ne e

    acted-flt : ∀ {x y g L} (ρ : Role 0 x y) (k : LCut L) → 0 ≡ x → fltproj-msg {g = g} ρ k ≢ stop
    acted-flt (sender _)      k _ ()
    acted-flt (receiver ne _) k e _ = ne e
    acted-flt (outside ne _)  k e _ = ne e

    idle-empty : ∀ {G'} (κ : ACut G') → First0 G' → acutproj 0 κ ≡ stop → ∀ p → acutproj p κ ≡ stop
    idle-empty stop             _ _ p = refl
    idle-empty (dlv-msg c)      f q _ = ⊥-elim (acted (role 0 _ _) (acutproj 0 c) f q)
    idle-empty (flt-msg c)      f q _ = ⊥-elim (acted-flt (role 0 _ _) (acutproj 0 c) f q)
    idle-empty (dlv-choice _ _) ()
    idle-empty (flt-choice _ _) ()

    send≢stop : ∀ {q g L} {k : LCut L} → stop ≢ cont-send {q} {g} k
    send≢stop ()

  -- Ledger Y-13.
  not-a-cut : ¬ Σ (ACut G) (λ κ → (acutproj 0 κ ≡ stop) × (acutproj 2 κ ≡ cont-send stop))
  not-a-cut (κ , e₀ , e₂) = send≢stop (trans (sym (idle-empty κ refl e₀ 2)) e₂)

  G' : Global
  G' = msg 2 3 b (msg 0 1 a end)

  -- The same family, after the swap: every party's projection is unchanged
  -- and the cut is causal and consistent for all four parties.
  swapped : ACut G'
  swapped = dlv-msg stop

  -- Ledger Y-13.
  same-projections : (proj 0 G ≡ proj 0 G') × (proj 1 G ≡ proj 1 G')
                   × (proj 2 G ≡ proj 2 G') × (proj 3 G ≡ proj 3 G')
  same-projections = refl , refl , refl , refl

  -- Ledger Y-13.
  realised : (acutproj 0 swapped ≡ stop) × (acutproj 1 swapped ≡ stop)
           × (acutproj 2 swapped ≡ cont-send stop) × (acutproj 3 swapped ≡ cont-recv stop)
  realised = refl , refl , refl , refl

  -- Ledger Y-13.
  swapped-world : Causal swapped
                × AConsistent 0 swapped × AConsistent 1 swapped
                × AConsistent 2 swapped × AConsistent 3 swapped
  swapped-world = dlv-msg stop , dlv-msg stop , dlv-msg stop , dlv-msg stop , dlv-msg stop

----------------------------------------------------------------------
-- (Y-11) Empty queues are synchronous.  A cut is settled exactly when every
-- channel's queue is empty along every run; there p's view and restricted
-- grade are the synchronous ones of the completion, so Y-2 is K-1.

-- Every cut has a run: take the left branch at each choice.
some-run : ∀ {G} (κ : ACut G) → Run κ
some-run stop               = stop
some-run (dlv-msg c)        = dlv-msg (some-run c)
some-run (flt-msg c)        = flt-msg (some-run c)
some-run (dlv-choice c₁ c₂) = dlv-left (some-run c₁)
some-run (flt-choice c₁ c₂) = flt-left (some-run c₁)

-- No channel holds anything in flight, along any run.
NoQueue : ∀ {G} → ACut G → Set
NoQueue κ = ∀ s r (π : Run κ) → queue (log s r π) ≡ []

queue-onChan-dlv : ∀ s r x y g es → queue (onChan s r x y (dlv g) es) ≡ queue es
queue-onChan-dlv s r x y g es with x ≟ s | y ≟ r
... | yes _ | yes _ = refl
... | yes _ | no  _ = refl
... | no  _ | _     = refl

-- An interaction is on its own channel.
onChan-hit : ∀ x y e es → onChan x y x y e es ≡ e ∷ es
onChan-hit x y e es with x ≟ x | y ≟ y
... | yes _ | yes _  = refl
... | yes _ | no  ne = ⊥-elim (ne refl)
... | no  ne | _     = ⊥-elim (ne refl)

flt-queued : ∀ x y g es → queue (onChan x y x y (flt g) es) ≢ []
flt-queued x y g es e with trans (sym (cong queue (onChan-hit x y (flt g) es))) e
... | ()

-- Ledger Y-11.
settled-noqueue : ∀ {G} {κ : ACut G} → Settled κ → NoQueue κ
settled-noqueue t s r stop = refl
settled-noqueue t s r (dlv-msg {x} {y} {g} π) =
  trans (queue-onChan-dlv s r x y g (log s r π)) (settled-noqueue (settled-inv t) s r π)
settled-noqueue t s r (flt-msg π) = ⊥-elim (settled-inv t)
settled-noqueue t s r (dlv-left {x} {y} {g} π) =
  trans (queue-onChan-dlv s r x y g (log s r π)) (settled-noqueue (fst (settled-inv t)) s r π)
settled-noqueue t s r (dlv-right {x} {y} {g} π) =
  trans (queue-onChan-dlv s r x y g (log s r π)) (settled-noqueue (snd (settled-inv t)) s r π)
settled-noqueue t s r (flt-left π) = ⊥-elim (settled-inv t)
settled-noqueue t s r (flt-right π) = ⊥-elim (settled-inv t)

-- Ledger Y-11.
noqueue-settled : ∀ {G} (κ : ACut G) → NoQueue κ → Settled κ
noqueue-settled stop _ = stop
noqueue-settled (dlv-msg {x} {y} {g} c) n =
  dlv-msg (noqueue-settled c (λ s r π → trans (sym (queue-onChan-dlv s r x y g (log s r π))) (n s r (dlv-msg π))))
noqueue-settled (flt-msg {x} {y} {g} c) n =
  ⊥-elim (flt-queued x y g (log x y (some-run c)) (n x y (flt-msg (some-run c))))
noqueue-settled (dlv-choice {x} {y} {g} c₁ c₂) n =
  dlv-choice (noqueue-settled c₁ (λ s r π → trans (sym (queue-onChan-dlv s r x y g (log s r π))) (n s r (dlv-left π))))
             (noqueue-settled c₂ (λ s r π → trans (sym (queue-onChan-dlv s r x y g (log s r π))) (n s r (dlv-right π))))
noqueue-settled (flt-choice {x} {y} {g} c₁ c₂) n =
  ⊥-elim (flt-queued x y g (log x y (some-run c₁)) (n x y (flt-left (some-run c₁))))

-- With every queue empty, p's view and restricted grade are the synchronous
-- ones of the completion: Y-2's equation is K-1's.
-- Ledger Y-11.
noqueue-view : ∀ p G (κ : ACut G) → NoQueue κ → aview p G κ ≡ proj p (G ↾ complete κ)
noqueue-view p G κ n =
  trans (cong (aview p G) (sym (embed-complete (noqueue-settled κ n)))) (aview-embed p G (complete κ))

-- Ledger Y-11.
noqueue-grade : ∀ p G (κ : ACut G) → NoQueue κ → grade↾ₐ p G κ ≡ grade↾ p (G ↾ complete κ)
noqueue-grade p G κ n =
  trans (cong (grade↾ₐ p G) (sym (embed-complete (noqueue-settled κ n)))) (grade↾ₐ-embed p G (complete κ))

----------------------------------------------------------------------
-- (Y-12) The charging rule is forced.  Async.grade↾ₐ charges an interaction
-- in flight to its sender, at send, and to nobody else.  The two other
-- readings each break Y-2 at the smallest in-flight cut, for any grade
-- g ≢ 𝟙:
--
--   at send     everyone pays at send, the receiver too: the completion's
--               synchronous grade.  The waiting receiver is overcharged.
--   at receipt  nobody pays until delivery.  The sender, whose local cut
--               already holds the send, is undercharged.

-- Charge at send: the completion's restricted grade.
grade↾-at-send : Party → (G : Global) → ACut G → Grade
grade↾-at-send p G κ = grade↾ p (G ↾ complete κ)

-- Charge at receipt: an interaction in flight costs nobody anything yet.
grade↾-at-receipt : Party → (G : Global) → ACut G → Grade
grade↾-at-receipt p G                    stop               = 𝟙
grade↾-at-receipt p (msg s r g G)        (dlv-msg c)        = at (role p s r) g ⊗ grade↾-at-receipt p G c
grade↾-at-receipt p (msg s r g G)        (flt-msg c)        = 𝟙 ⊗ grade↾-at-receipt p G c
grade↾-at-receipt p (choice s r g G₁ G₂) (dlv-choice c₁ c₂) =
  at (role p s r) g ⊗ (grade↾-at-receipt p G₁ c₁ ⊕ grade↾-at-receipt p G₂ c₂)
grade↾-at-receipt p (choice s r g G₁ G₂) (flt-choice c₁ c₂) =
  𝟙 ⊗ (grade↾-at-receipt p G₁ c₁ ⊕ grade↾-at-receipt p G₂ c₂)

module ChargeForced (g : Grade) (g≢𝟙 : g ≢ 𝟙) where

  G : Global
  G = msg 0 1 g end

  -- 0 has sent, 1 has not received.
  κ : ACut G
  κ = flt-msg stop

  κ-world : Causal κ × AConsistent 0 κ × AConsistent 1 κ
  κ-world = flt-msg stop refl , flt-msg stop , flt-msg stop

  -- The rule in use holds here, for both parties (an instance of Y-2).
  -- Ledger Y-12.
  in-use : (grade↾ₐ 0 G κ ≡ lgrade (aview 0 G κ)) × (grade↾ₐ 1 G κ ≡ lgrade (aview 1 G κ))
  in-use = akcut-loss 0 G κ (fst κ-world) (fst (snd κ-world))
         , akcut-loss 1 G κ (fst κ-world) (snd (snd κ-world))

  -- Charging at send overcharges the waiting receiver.
  -- Ledger Y-12.
  at-send-breaks : ¬ (grade↾-at-send 1 G κ ≡ lgrade (aview 1 G κ))
  at-send-breaks e = g≢𝟙 (trans (sym (IsSeqMonoid.unitʳ seq g)) e)

  -- Charging at receipt undercharges the sender.
  -- Ledger Y-12.
  at-receipt-breaks : ¬ (grade↾-at-receipt 0 G κ ≡ lgrade (aview 0 G κ))
  at-receipt-breaks e =
    g≢𝟙 (sym (trans (sym (IsSeqMonoid.unitˡ seq 𝟙)) (trans e (IsSeqMonoid.unitʳ seq g))))
