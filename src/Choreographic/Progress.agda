{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- Progress for the relational step of Operational.agda, and its limit.
--
-- "Deadlock freedom by design" is checked here against `Step` as it is
-- defined, not against a new semantics.  Two facts:
--
--   * a state headed by a message can always step (`msg-progress`), and
--     `end` cannot (`end-stuck`);
--   * a state headed by a choice can never step (`choice-stuck`): `Step`
--     has no rule for `choice`.  So the statement "every well-formed,
--     everywhere-projectable state other than `end` can step" is false
--     (`not-deadlock-free`).  The witness is `0 → 1 chooses { end | end }`.
--
-- Nothing here says a choreography with choice deadlocks in an intended
-- semantics; it says the checked step relation does not yet cover choice,
-- so no deadlock-freedom claim for the full `Global` follows from it.
-- Ledger D-1 to D-3.
open import ResourceAlgebra.Core

module Choreographic.Progress (R : ResourceAlgebra) where

open import ResourceAlgebra.Prelude
open import Choreographic.Party
open import Choreographic.Global      R
open import Choreographic.Local       R
open import Choreographic.Projection  R
open import Choreographic.Swap        R using (Disjoint)
open import Choreographic.Operational R
open ResourceAlgebra R

-- A state can step when some event takes it somewhere.
CanStep : Global → Set
CanStep G = Σ Event (λ e → Σ Global (λ t → Step e G t))

-- D-1.  Message-headed states step; the head fires.
msg-progress : ∀ s r g G → CanStep (msg s r g G)
msg-progress s r g G = (s ⇒ r ⟨ g ⟩) , (G , fire)

-- D-2.  `end` and choice-headed states do not step.
end-stuck : ¬ CanStep end
end-stuck (_ , (_ , ()))

-- Ledger D-2.
choice-stuck : ∀ {s r g G₁ G₂} → ¬ CanStep (choice s r g G₁ G₂)
choice-stuck (_ , (_ , ()))

-- The witness: well-formed, projectable for every party, and not `end`.
stuck : Global
stuck = choice 0 1 𝟙 end end

-- Ledger D-3.
stuck-wf : WellFormed stuck
stuck-wf = choice (λ ()) end end

merge-refl : ∀ p {s r} (ρ : Role p s r) G → Merge p ρ G G
merge-refl p (sender _)     G = tt
merge-refl p (receiver _ _) G = tt
merge-refl p (outside _ _)  G = refl

-- Ledger D-3.
stuck-projectable : ∀ p → Projectable p stuck
stuck-projectable p = choice end end (merge-refl p (role p 0 1) end)

stuck≢end : stuck ≢ end
stuck≢end ()

-- D-3.  Deadlock freedom of `Step` over all of `Global` is refuted.
DeadlockFree : Set
DeadlockFree = ∀ G → WellFormed G → (∀ p → Projectable p G) → G ≢ end → CanStep G

-- Ledger D-3.
not-deadlock-free : ¬ DeadlockFree
not-deadlock-free df = choice-stuck (df stuck stuck-wf stuck-projectable stuck≢end)

-- On the fragment `Step` does cover, progress holds: a choice-free state
-- is `end` or can step.
ChoiceFree : Global → Set
ChoiceFree end                = ⊤
ChoiceFree (msg _ _ _ G)      = ChoiceFree G
ChoiceFree (choice _ _ _ _ _) = ⊥

-- Ledger D-1.
choice-free-progress : ∀ G → ChoiceFree G → (G ≡ end) ⊎ CanStep G
choice-free-progress end                _  = inj₁ refl
choice-free-progress (msg s r g G)      _  = inj₂ (msg-progress s r g G)
choice-free-progress (choice _ _ _ _ _) ()

-- Steps stay inside the fragment, so progress holds along every run.
-- Ledger D-1.
step-choice-free : ∀ {e G t} → Step e G t → ChoiceFree G → ChoiceFree t
step-choice-free fire        cf = cf
step-choice-free (pass _ st) cf = step-choice-free st cf

-- Projection is not complete for local sends.
--
-- `Operational.step-proj` is the sound direction: a step of the global
-- state shows up in every party's projection.  The converse, read from the
-- sender's side as asynchronous sending wants it ("a party whose local type
-- is headed by a send can fire it"), is false for `Step`.  In
-- `2 → 1 . 0 → 1`, party 0's local type is `send 1`, it takes part in
-- nothing earlier, and still `Step` refuses `0 → 1`: the head shares the
-- receiver 1, so the event is neither the head nor disjoint from it.
-- Ledger D-4.
blocked : Global
blocked = msg 2 1 𝟙 (msg 0 1 𝟙 end)

blocked-wf : WellFormed blocked
blocked-wf = msg (λ ()) (msg (λ ()) end)

-- Ledger D-4.
sender-ready : proj 0 blocked ≡ send 1 𝟙 end
sender-ready = refl

blocked-at : ¬ StepAt (0 ⇒ 1 ⟨ 𝟙 ⟩) blocked
blocked-at (inj₁ (() , _))
blocked-at (inj₂ d) = Disjoint.r≢r' d refl

-- Ledger D-4.
sender-blocked : ∀ {t} → ¬ Step (0 ⇒ 1 ⟨ 𝟙 ⟩) blocked t
sender-blocked st = blocked-at (step-at st)

LocalSendComplete : Set
LocalSendComplete = ∀ G s r g L → WellFormed G → proj s G ≡ send r g L
                  → Σ Global (λ t → Step (s ⇒ r ⟨ g ⟩) G t)

-- Ledger D-4.
not-local-send-complete : ¬ LocalSendComplete
not-local-send-complete c with c blocked 0 1 𝟙 end blocked-wf refl
... | (_ , st) = sender-blocked st
