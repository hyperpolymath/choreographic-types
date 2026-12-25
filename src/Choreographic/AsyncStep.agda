{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- An asynchronous step relation: sending and receiving are separate steps.
--
-- A state is a global type in which some interactions are marked as sent
-- and not yet received (`flt`).  The messages in flight from s to r, read
-- front to back, are the queue of the channel (s , r).  A party acts on an
-- interaction only when it takes part in nothing earlier that it still has
-- to do: an unsent earlier interaction blocks its sender and its receiver,
-- an earlier message in flight blocks only its receiver.  So a channel is
-- received in order.  Choice is carried but, as in `Operational.Step`, has
-- no rule; the results below are for the choice-free fragment.
-- Ledger AS-1 to AS-4.
open import ResourceAlgebra.Core

module Choreographic.AsyncStep (R : ResourceAlgebra) where

open import ResourceAlgebra.Prelude
open import Choreographic.Party
open import Choreographic.Global      R
open import Choreographic.Local       R
open import Choreographic.Projection  R
open import Choreographic.Swap        R using (Disjoint)
open import Choreographic.Operational R
open import Choreographic.Progress    R using (blocked)
open ResourceAlgebra R

data AState : Set where
  end    : AState
  msg    : (s r : Party) → Grade → AState → AState            -- not yet sent
  flt    : (s r : Party) → Grade → AState → AState            -- sent, in flight
  choice : (s r : Party) → Grade → Global → Global → AState   -- no rule

-- A global type is a state with nothing in flight.
emb : Global → AState
emb end                  = end
emb (msg s r g G)        = msg s r g (emb G)
emb (choice s r g G₁ G₂) = choice s r g G₁ G₂

-- `AStep p A B`: party p acts, taking A to B.
data AStep : Party → AState → AState → Set where
  send      : ∀ {s r g A} → AStep s (msg s r g A) (flt s r g A)
  recv      : ∀ {s r g A} → AStep r (flt s r g A) A
  under-msg : ∀ {p s r g A B} → p ≢ s → p ≢ r → AStep p A B
            → AStep p (msg s r g A) (msg s r g B)
  under-flt : ∀ {p s r g A B} → p ≢ r → AStep p A B
            → AStep p (flt s r g A) (flt s r g B)

CanAStep : AState → Set
CanAStep A = Σ Party (λ p → Σ AState (λ B → AStep p A B))

-- AS-1.  Every synchronous step is a send by its source followed by a
-- receive by its destination.
sync-async : ∀ {e G t} → Step e G t
           → Σ AState (λ M → Σ (AStep (src e) (emb G) M) (λ _ → AStep (dst e) M (emb t)))
sync-async fire = _ , (send , recv)
sync-async (pass d st) with sync-async st
... | M , (a , b) =
  _ , ( under-msg (Disjoint.s≢s' d) (Disjoint.s≢r' d) a
      , under-msg (Disjoint.r≢s' d) (Disjoint.r≢r' d) b )

-- The choice-free fragment.
ChoiceFreeₐ : AState → Set
ChoiceFreeₐ end                = ⊤
ChoiceFreeₐ (msg _ _ _ A)      = ChoiceFreeₐ A
ChoiceFreeₐ (flt _ _ _ A)      = ChoiceFreeₐ A
ChoiceFreeₐ (choice _ _ _ _ _) = ⊥

-- Is anything in flight?
InFlight : AState → Set
InFlight end                = ⊥
InFlight (msg _ _ _ A)      = InFlight A
InFlight (flt _ _ _ _)      = ⊤
InFlight (choice _ _ _ _ _) = ⊥

-- AS-2.  Progress: a choice-free state is `end` or can step.  A state with
-- a message in flight is not `end`, so it can step.
progress : ∀ A → ChoiceFreeₐ A → (A ≡ end) ⊎ CanAStep A
progress end                _  = inj₁ refl
progress (msg s r g A)      _  = inj₂ (s , (_ , send))
progress (flt s r g A)      _  = inj₂ (r , (_ , recv))
progress (choice _ _ _ _ _) ()

-- AS-3.  No message is lost: a choice-free state with no step left is
-- `end`, and nothing is in flight there.
stuck-end : ∀ A → ChoiceFreeₐ A → ¬ CanAStep A → A ≡ end
stuck-end end                _  _  = refl
stuck-end (msg s r g A)      _  ns = ⊥-elim′ (ns (s , (_ , send)))
  where ⊥-elim′ : {X : Set} → ⊥ → X
        ⊥-elim′ ()
stuck-end (flt s r g A)      _  ns = ⊥-elim′ (ns (r , (_ , recv)))
  where ⊥-elim′ : {X : Set} → ⊥ → X
        ⊥-elim′ ()
stuck-end (choice _ _ _ _ _) () _

-- Ledger AS-3.
no-loss : ∀ A → ChoiceFreeₐ A → ¬ CanAStep A → ¬ InFlight A
no-loss end                _  _  ()
no-loss (msg s r g A)      _  ns _ = ns (s , (_ , send))
no-loss (flt s r g A)      _  ns _ = ns (r , (_ , recv))
no-loss (choice _ _ _ _ _) () _

-- AS-4.  The state where `Step` refuses party 0's send (Progress D-4) lets
-- 0 send here: 0 takes part in nothing earlier.
blocked-sends : AStep 0 (emb blocked) (msg 2 1 𝟙 (flt 0 1 𝟙 end))
blocked-sends = under-msg (λ ()) (λ ()) send
