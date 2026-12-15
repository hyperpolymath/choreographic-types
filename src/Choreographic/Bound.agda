{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- K-CUT-WARRANT, fragment: the bound.
--
-- The type upper-bounds discoverability but cannot determine it.  Made
-- precise: at every world p considers possible, the global grade is bounded
-- by p's own restricted grade — which p knows (Kripke.knows-own-grade) —
-- and the direction of the bound is set by where the sequence unit 𝟙 sits
-- in the algebra's order:
--
--   every grade in G is ≽ 𝟙   ⇒   grade↾ p G ≼ grade G    (HWM; MaxPlus on vals)
--   every grade in G is ≼ 𝟙   ⇒   grade G ≼ grade↾ p G    (Loss: 𝟙 = fin 0 is top)
--
-- This is the first place the family's order structure is used: ⊗ must be
-- monotone (IsOrdered), and ⊕ monotone (every resource algebra).  K-CUT-LOSS
-- needed neither (PROOF-STATUS K-4).
open import ResourceAlgebra.Core

module Choreographic.Bound (R : ResourceAlgebra) (ord : IsOrdered R) where

open import ResourceAlgebra.Prelude
open import Choreographic.Party
open import Choreographic.Global     R
open import Choreographic.Local      R
open import Choreographic.Projection R
open import Choreographic.Kripke     R
open import EpistemicTypes.Warrant using (SoundWarrant)
open ResourceAlgebra R
open IsOrdered ord

-- A predicate holding of every grade carried by a global type.
data Each (P : Grade → Set) : Global → Set where
  end    : Each P end
  msg    : ∀ {s r g G} → P g → Each P G → Each P (msg s r g G)
  choice : ∀ {s r g G₁ G₂} → P g → Each P G₁ → Each P G₂ → Each P (choice s r g G₁ G₂)

-- Establish P for every interaction grade from a proof valid for all grades.
each-of : ∀ {P} → (∀ g → P g) → ∀ G → Each P G
each-of h end                   = end
each-of h (msg s r g G)         = msg (h g) (each-of h G)
each-of h (choice s r g G₁ G₂)  = choice (h g) (each-of h G₁) (each-of h G₂)

-- What an Each proof holds at a node, by recursion on the type.  Inverting
-- through it matches only the proof, at a variable index, so no constructor
-- injectivity is needed (no UnsupportedIndexedMatch under
-- --cubical-compatible).
EachAt : (Grade → Set) → Global → Set
EachAt P end                  = ⊤
EachAt P (msg _ _ g G)        = Σ (P g) (λ _ → Each P G)
EachAt P (choice _ _ g G₁ G₂) = Σ (P g) (λ _ → Σ (Each P G₁) (λ _ → Each P G₂))

each-inv : ∀ {P G} → Each P G → EachAt P G
each-inv end              = tt
each-inv (msg h e)        = h , e
each-inv (choice h e₁ e₂) = h , e₁ , e₂

-- Preserve a predicate on interaction grades when truncating at any cut.
each-cut : ∀ {P G} → Each P G → (c : Cut G) → Each P (G ↾ c)
each-cut e stop                = end
each-cut e (cont-msg c)        = msg (fst (each-inv e)) (each-cut (snd (each-inv e)) c)
each-cut e (cont-choice c₁ c₂) =
  choice (fst (each-inv e)) (each-cut (fst (snd (each-inv e))) c₁) (each-cut (snd (snd (each-inv e))) c₂)

≡-≼ : ∀ {a b c} → a ≡ b → b ≼ c → a ≼ c
≡-≼ refl q = q

----------------------------------------------------------------------
-- Unit below every grade: the restricted grade is below the global one.
at-≼ : ∀ {p s r} (ρ : Role p s r) {g} → 𝟙 ≼ g → at ρ g ≼ g
at-≼ (sender _)     {g} _ = ≼-refl g
at-≼ (receiver _ _) {g} _ = ≼-refl g
at-≼ (outside _ _)      u = u

-- Ledger W-4.
grade↾-≼ : ∀ p {G} → Each (𝟙 ≼_) G → grade↾ p G ≼ grade G
grade↾-≼ p end                                        = ≼-refl 𝟙
grade↾-≼ p {msg s r g G}        (msg u e)             =
  ⊗-mono (at-≼ (role p s r) u) (grade↾-≼ p e)
grade↾-≼ p {choice s r g G₁ G₂} (choice u e₁ e₂)      =
  ⊗-mono (at-≼ (role p s r) u) (⊕-mono (grade↾-≼ p e₁) (grade↾-≼ p e₂))

----------------------------------------------------------------------
-- Unit above every grade: the global grade is below the restricted one.
≼-at : ∀ {p s r} (ρ : Role p s r) {g} → g ≼ 𝟙 → g ≼ at ρ g
≼-at (sender _)     {g} _ = ≼-refl g
≼-at (receiver _ _) {g} _ = ≼-refl g
≼-at (outside _ _)      u = u

-- Ledger W-4.
grade-≼↾ : ∀ p {G} → Each (_≼ 𝟙) G → grade G ≼ grade↾ p G
grade-≼↾ p end                                        = ≼-refl 𝟙
grade-≼↾ p {msg s r g G}        (msg u e)             =
  ⊗-mono (≼-at (role p s r) u) (grade-≼↾ p e)
grade-≼↾ p {choice s r g G₁ G₂} (choice u e₁ e₂)      =
  ⊗-mono (≼-at (role p s r) u) (⊕-mono (grade-≼↾ p e₁) (grade-≼↾ p e₂))

----------------------------------------------------------------------
-- K-CUT-WARRANT (bound form).  At every world p considers possible, the
-- global grade up to the cut is bounded by p's own restricted grade.
module _ (G : Global) (p : Party) where
  open Frame G

  -- The restricted grade at w is a lower bound at every world p cannot
  -- distinguish from w, provided every interaction grade is above 𝟙.
  -- Ledger W-5.
  knows-lower-bound : Each (𝟙 ≼_) G → ∀ w
                    → Knows p w (λ w' → grade↾ p (G ↾ cut w) ≼ grade (G ↾ cut w'))
  knows-lower-bound e w w' s =
    ≡-≼ (sym (knows-own-grade p w w' s)) (grade↾-≼ p (each-cut e (cut w')))

  -- The restricted grade at w is an upper bound at every world p cannot
  -- distinguish from w, provided every interaction grade is below 𝟙.
  -- Ledger W-5.
  knows-upper-bound : Each (_≼ 𝟙) G → ∀ w
                    → Knows p w (λ w' → grade (G ↾ cut w') ≼ grade↾ p (G ↾ cut w))
  knows-upper-bound e w w' s =
    ≼-trans (grade-≼↾ p (each-cut e (cut w'))) (≡-≼ (knows-own-grade p w w' s) (≼-refl _))

  -- Construct a sound warrant whose evidence type is knowledge of the
  -- lower bound.  knows-lower-bound supplies an evidence token separately.
  -- Ledger W-5.
  lower-bound-warrant : Each (𝟙 ≼_) G → ∀ w
                      → SoundWarrant Party p (grade↾ p (G ↾ cut w) ≼ grade (G ↾ cut w))
  lower-bound-warrant e w = sound-warrant p w (λ w' → grade↾ p (G ↾ cut w) ≼ grade (G ↾ cut w'))
