{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- Confluence of whole runs of `AStep`.
--
-- Two facts about single steps give it: steps of different parties join in
-- one step each (AsyncStep.diamond), and a party has at most one step
-- (`deterministic`).  Tiling those squares joins any two runs from the
-- same state; termination is not used.  This is stronger than what
-- Newman's lemma asks for (local confluence, where the joining runs may be
-- long, plus termination), so the lemma is not needed here.
--
-- With termination (AsyncStep.step-size) every state has exactly one
-- normal form: every maximal run from a state ends in the same state.
-- That state is `end`, or the first unresolved choice, for which `AStep`
-- has no rule.
-- Ledger AC-1 to AC-3.
open import ResourceAlgebra.Core

module Choreographic.AsyncConfluence (R : ResourceAlgebra) where

open import ResourceAlgebra.Prelude
open import Choreographic.Party
open import Choreographic.Global        R
open import Choreographic.AsyncStep     R
open import Choreographic.AsyncQueueSem R using (_×_)
open import Choreographic.AsyncFlush    R using (Star; nil; cons)
open ResourceAlgebra R

absurdc : {X : Set} → ⊥ → X
absurdc ()

det : ∀ A {p B C} → Inv p A B → Inv p A C → B ≡ C
det end                ()
det (choice _ _ _ _ _) ()
det (msg s r g A) (i-send _)      (i-send _)      = refl
det (msg s r g A) (i-send e)      (i-under m _ _) = absurdc (m e)
det (msg s r g A) (i-under m _ _) (i-send e)      = absurdc (m e)
det (msg s r g A) (i-under _ _ a) (i-under _ _ b) = cong (msg s r g) (det A (inv a) (inv b))
det (flt s r g A) (i-recv _)      (i-recv _)      = refl
det (flt s r g A) (i-recv e)      (i-under n _)   = absurdc (n e)
det (flt s r g A) (i-under n _)   (i-recv e)      = absurdc (n e)
det (flt s r g A) (i-under _ a)   (i-under _ b)   = cong (flt s r g) (det A (inv a) (inv b))

-- A party has at most one step.
-- Ledger AC-1.
deterministic : ∀ {p A B C} → AStep p A B → AStep p A C → B ≡ C
deterministic {A = A} a b = det A (inv a) (inv b)

-- No step, or one.
Opt : AState → AState → Set
Opt A B = (A ≡ B) ⊎ Σ Party (λ p → AStep p A B)

opt-star : ∀ {A B C} → Opt A B → Star B C → Star A C
opt-star (inj₁ refl)    π = π
opt-star (inj₂ (_ , a)) π = cons a π

strip-same : ∀ {p q A B C₁ C} → p ≡ q → AStep p A B → AStep q A C₁ → Star C₁ C
           → Σ AState (λ D → Star B D × Opt C D)
strip-same {p} {A = A} {B} {C = C} refl a b π =
  C , (subst (λ X → Star X C) (sym (deterministic a b)) π , inj₁ refl)

-- One step against a run.
strip : ∀ {p A B C} → AStep p A B → Star A C → Σ AState (λ D → Star B D × Opt C D)
strip-dec : ∀ {p q A B C₁ C} → Dec (p ≡ q) → AStep p A B → AStep q A C₁ → Star C₁ C
          → Σ AState (λ D → Star B D × Opt C D)

strip {p} a nil = _ , (nil , inj₂ (p , a))
strip {p} a (cons {q} b π) = strip-dec (p ≟ q) a b π

strip-dec (yes e) a b π = strip-same e a b π
strip-dec (no ne) a b π with diamond ne a b
... | D₁ , (b' , a') with strip a' π
... | D , (σ , o) = D , (cons b' σ , o)

-- Ledger AC-2.
confluence : ∀ {A B C} → Star A B → Star A C → Σ AState (λ D → Star B D × Star C D)
confluence nil        ρ = _ , (ρ , nil)
confluence (cons a π) ρ with strip a ρ
... | D₁ , (σ , o) with confluence π σ
... | D , (τ , υ) = D , (τ , opt-star o υ)

----------------------------------------------------------------------
-- Normal forms.

Normal : AState → Set
Normal A = ∀ {p B} → ¬ AStep p A B

star-normal : ∀ {A B} → Normal A → Star A B → A ≡ B
star-normal n nil        = refl
star-normal n (cons a _) = absurdc (n a)

-- Two normal forms of one state are equal.
-- Ledger AC-3.
normal-unique : ∀ {A B C} → Star A B → Normal B → Star A C → Normal C → B ≡ C
normal-unique π nb ρ nc with confluence π ρ
... | D , (τ , υ) = trans (star-normal nb τ) (sym (star-normal nc υ))

-- Every state has one: run the head until `end` or a choice.
norm : AState → AState
norm end                  = end
norm (msg _ _ _ A)        = norm A
norm (flt _ _ _ A)        = norm A
norm (choice s r g G₁ G₂) = choice s r g G₁ G₂

norm-run : ∀ A → Star A (norm A)
norm-run end                = nil
norm-run (msg _ _ _ A)      = cons send (cons recv (norm-run A))
norm-run (flt _ _ _ A)      = cons recv (norm-run A)
norm-run (choice _ _ _ _ _) = nil

norm-normal : ∀ A → Normal (norm A)
norm-normal end                a = inv a
norm-normal (msg _ _ _ A)      a = norm-normal A a
norm-normal (flt _ _ _ A)      a = norm-normal A a
norm-normal (choice _ _ _ _ _) a = inv a

-- Every maximal run from A ends at `norm A`.
-- Ledger AC-3.
maximal-run : ∀ {A B} → Star A B → Normal B → B ≡ norm A
maximal-run {A} π nb = normal-unique π nb (norm-run A) (norm-normal A)
