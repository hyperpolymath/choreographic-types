{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- When does receiving everything in flight give a synchronous state?
--
-- AsyncStep.agda refuted the unconditional claim (AS-7).  The corrected
-- one: let A be reachable from `emb G` by asynchronous steps.  If the
-- receiver of every message in flight in A takes part in no earlier unsent
-- interaction (`Ready`), then G reaches `flush A` by synchronous steps.
-- The condition is needed: the AS-7 state is reachable, is not `Ready`,
-- and its flush is not reached.
--
-- `Ready` says each receiver could take its message now.  It is the
-- counterpart, on marked global types, of causality for cuts (Async.agda:
-- the receiver of an interaction in flight does nothing later).
-- Ledger AF-1 to AF-3.
open import ResourceAlgebra.Core

module Choreographic.AsyncFlush (R : ResourceAlgebra) where

open import ResourceAlgebra.Prelude
open import Choreographic.Party
open import Choreographic.Global        R
open import Choreographic.Swap          R using (Disjoint; disjoint)
open import Choreographic.Operational   R
open import Choreographic.Progress      R using (blocked)
open import Choreographic.AsyncStep     R
open import Choreographic.AsyncQueueSem R using (List; []; _∷_; _++_; _×_)
open ResourceAlgebra R

-- The unsent interactions above a position, nearest first.
Ctx : Set
Ctx = List (Party × Party)

-- x takes part in none of them.
Free : Ctx → Party → Set
Free []             x = ⊤
Free ((s , r) ∷ cs) x = (x ≢ s) × (x ≢ r) × Free cs x

free-drop : ∀ pre {c cs x} → Free (pre ++ (c ∷ cs)) x → Free (pre ++ cs) x
free-drop []                (_ , (_ , f)) = f
free-drop ((s , r) ∷ pre)   (m , (n , f)) = m , (n , free-drop pre f)

----------------------------------------------------------------------
-- Asynchronous and synchronous runs.

data Star : AState → AState → Set where
  nil  : ∀ {A} → Star A A
  cons : ∀ {p A B C} → AStep p A B → Star B C → Star A C

-- Synchronous runs whose events all stay clear of the context.
data RunD (cs : Ctx) : Global → Global → Set where
  nil  : ∀ {G} → RunD cs G G
  cons : ∀ {e G t G'} → Free cs (src e) → Free cs (dst e) → Step e G t → RunD cs t G' → RunD cs G G'

Steps : Global → Global → Set
Steps = RunD []

under : ∀ {cs s r g G G'} → RunD ((s , r) ∷ cs) G G' → RunD cs (msg s r g G) (msg s r g G')
under nil = nil
under (cons (m , (n , fs)) (m' , (n' , fr)) st rest) =
  cons fs fr (pass (disjoint m n m' n') st) (under rest)

----------------------------------------------------------------------
-- How a reachable state sits over the global type it came from: every
-- interaction of G is still unsent, in flight, or gone.  One sent or gone
-- had its sender clear of the earlier unsent interactions; one gone had
-- its receiver clear of them too.
data Cover (cs : Ctx) : Global → AState → Set where
  c-end    : Cover cs end end
  c-keep   : ∀ {s r g G A} → Cover ((s , r) ∷ cs) G A → Cover cs (msg s r g G) (msg s r g A)
  c-sent   : ∀ {s r g G A} → Free cs s → Cover cs G A → Cover cs (msg s r g G) (flt s r g A)
  c-gone   : ∀ {s r g G A} → Free cs s → Free cs r → Cover cs G A → Cover cs (msg s r g G) A
  c-choice : ∀ {s r g G₁ G₂} → Cover cs (choice s r g G₁ G₂) (choice s r g G₁ G₂)

cover-emb : ∀ cs G → Cover cs G (emb G)
cover-emb cs end                  = c-end
cover-emb cs (msg s r g G)        = c-keep (cover-emb ((s , r) ∷ cs) G)
cover-emb cs (choice s r g G₁ G₂) = c-choice

cover-drop : ∀ pre {c cs G A} → Cover (pre ++ (c ∷ cs)) G A → Cover (pre ++ cs) G A
cover-drop pre c-end              = c-end
cover-drop pre (c-keep {s} {r} k) = c-keep (cover-drop ((s , r) ∷ pre) k)
cover-drop pre (c-sent fs k)      = c-sent (free-drop pre fs) (cover-drop pre k)
cover-drop pre (c-gone fs fr k)   = c-gone (free-drop pre fs) (free-drop pre fr) (cover-drop pre k)
cover-drop pre c-choice           = c-choice

keep-step : ∀ {cs s r g G A p B} → Cover ((s , r) ∷ cs) G A → Free cs p
          → (∀ {B'} → Free ((s , r) ∷ cs) p → AStep p A B' → Cover ((s , r) ∷ cs) G B')
          → InvMsg p s r g A B → Cover cs (msg s r g G) B
keep-step {cs} k fp ih (i-send e)      = c-sent (subst (Free cs) e fp) (cover-drop [] k)
keep-step      k fp ih (i-under m n a) = c-keep (ih (m , (n , fp)) a)

sent-step : ∀ {cs s r g G A p B} → Free cs s → Cover cs G A → Free cs p
          → (∀ {B'} → AStep p A B' → Cover cs G B')
          → InvFlt p s r g A B → Cover cs (msg s r g G) B
sent-step {cs} fs k fp ih (i-recv e)    = c-gone fs (subst (Free cs) e fp) k
sent-step      fs k fp ih (i-under n a) = c-sent fs (ih a)

absurdf : {X : Set} → ⊥ → X
absurdf ()

-- A step keeps the cover, provided the actor is clear of the context.
-- Ledger AF-1.
cover-step : ∀ {cs G A p B} → Cover cs G A → Free cs p → AStep p A B → Cover cs G B
cover-step c-end            fp a = absurdf (inv a)
cover-step (c-keep k)       fp a = keep-step k fp (λ f a' → cover-step k f a') (inv a)
cover-step (c-sent fs k)    fp a = sent-step fs k fp (λ a' → cover-step k fp a') (inv a)
cover-step (c-gone fs fr k) fp a = c-gone fs fr (cover-step k fp a)
cover-step c-choice         fp a = absurdf (inv a)

-- Ledger AF-1.
cover-star : ∀ {G A B} → Cover [] G A → Star A B → Cover [] G B
cover-star k nil        = k
cover-star k (cons a π) = cover-star (cover-step k tt a) π

-- Ledger AF-1.
reachable-cover : ∀ {G A} → Star (emb G) A → Cover [] G A
reachable-cover {G} π = cover-star (cover-emb [] G) π

----------------------------------------------------------------------
-- The condition: the receiver of every message in flight takes part in no
-- earlier unsent interaction.
Ready : Ctx → AState → Set
Ready cs end                = ⊤
Ready cs (msg s r g A)      = Ready ((s , r) ∷ cs) A
Ready cs (flt s r g A)      = Free cs r × Ready cs A
Ready cs (choice _ _ _ _ _) = ⊤

-- Ledger AF-2.
flush-run : ∀ {cs G A} → Cover cs G A → Ready cs A → RunD cs G (flush A)
flush-run c-end            _          = nil
flush-run (c-keep k)       rd         = under (flush-run k rd)
flush-run (c-sent fs k)    (fr , rd)  = cons fs fr fire (flush-run k rd)
flush-run (c-gone fs fr k) rd         = cons fs fr fire (flush-run k rd)
flush-run c-choice         _          = nil

-- The corrected AS-7: from a state reachable from `emb G` in which every
-- receiver is ready, receiving everything in flight gives a state G
-- reaches by synchronous steps.
-- Ledger AF-2.
flush-reachable : ∀ {G A} → Star (emb G) A → Ready [] A → Steps G (flush A)
flush-reachable π rd = flush-run (reachable-cover π) rd

-- Unfolding: with nothing in flight every receiver is ready, and flushing
-- gives the global type back.
ready-emb : ∀ cs G → Ready cs (emb G)
ready-emb cs end                = tt
ready-emb cs (msg s r g G)      = ready-emb ((s , r) ∷ cs) G
ready-emb cs (choice _ _ _ _ _) = tt

flush-emb : ∀ G → flush (emb G) ≡ G
flush-emb end                = refl
flush-emb (msg s r g G)      = cong (msg s r g) (flush-emb G)
flush-emb (choice _ _ _ _ _) = refl

----------------------------------------------------------------------
-- The condition is needed.

-- A run has some length.
steps-reach : ∀ {G G'} → Steps G G' → Σ Nat (λ n → Reach n G G')
steps-reach nil                     = zero , refl
steps-reach (cons {e} _ _ st rest) with steps-reach rest
... | n , q = suc n , (e , (_ , (st , q)))

unready : AState
unready = msg 2 1 𝟙 (flt 0 1 𝟙 end)

-- Ledger AF-3.
unready-reachable : Star (emb blocked) unready
unready-reachable = cons blocked-sends nil

-- Ledger AF-3.
unready-not-ready : ¬ Ready [] unready
unready-not-ready ((_ , (n , _)) , _) = n refl

-- Ledger AF-3.
ready-needed : ¬ (∀ {G A} → Star (emb G) A → Steps G (flush A))
ready-needed f with steps-reach (f unready-reachable)
... | n , q = flush-unreachable n q
