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
-- Ledger AS-1 to AS-5.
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

-- Termination by a measure: 2 for each unsent interaction, 1 for each
-- message in flight.
size : AState → Nat
size end                = zero
size (msg _ _ _ A)      = suc (suc (size A))
size (flt _ _ _ A)      = suc (size A)
size (choice _ _ _ _ _) = zero

-- Every step lowers the measure by exactly one.
-- Ledger AS-5.
step-size : ∀ {p A B} → AStep p A B → size A ≡ suc (size B)
step-size send              = refl
step-size recv              = refl
step-size (under-msg _ _ a) = cong (λ n → suc (suc n)) (step-size a)
step-size (under-flt _ a)   = cong suc (step-size a)

-- Steps stay inside the choice-free fragment.
-- Ledger AS-5.
step-cf : ∀ {p A B} → AStep p A B → ChoiceFreeₐ A → ChoiceFreeₐ B
step-cf send              cf = cf
step-cf recv              cf = cf
step-cf (under-msg _ _ a) cf = step-cf a cf
step-cf (under-flt _ a)   cf = step-cf a cf

-- Runs that end at `end`.
data RunEnd : AState → Set where
  done : RunEnd end
  _∷_  : ∀ {p A B} → AStep p A B → RunEnd B → RunEnd A

len : ∀ {A} → RunEnd A → Nat
len done    = zero
len (_ ∷ π) = suc (len π)

-- Every choice-free state can run to `end` ...
-- Ledger AS-5.
to-end : ∀ A → ChoiceFreeₐ A → RunEnd A
to-end end                _  = done
to-end (msg s r g A)      cf = send ∷ (recv ∷ to-end A cf)
to-end (flt s r g A)      cf = recv ∷ to-end A cf
to-end (choice _ _ _ _ _) ()

-- ... and every run to `end` has exactly `size A` steps, whatever order
-- the parties act in.
-- Ledger AS-5.
run-length : ∀ {A} (π : RunEnd A) → len π ≡ size A
run-length done    = refl
run-length (a ∷ π) = trans (cong suc (run-length π)) (sym (step-size a))

-- From a global type with n messages that is 2n steps.
msgs : Global → Nat
msgs end                = zero
msgs (msg _ _ _ G)      = suc (msgs G)
msgs (choice _ _ _ _ _) = zero

twice : Nat → Nat
twice zero    = zero
twice (suc n) = suc (suc (twice n))

-- Ledger AS-5.
size-emb : ∀ G → size (emb G) ≡ twice (msgs G)
size-emb end                = refl
size-emb (msg _ _ _ G)      = cong (λ n → suc (suc n)) (size-emb G)
size-emb (choice _ _ _ _ _) = refl
