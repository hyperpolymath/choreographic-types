{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- K-CUT-WARRANT, transport component.
--
-- (T1) Party access.  p ⊑ q ("q sees at least what p sees") when every
--      distinction p's view makes, q's makes.  It is a preorder — the
--      Preorder record of epistemic-types, instantiated — and knowledge is
--      monotone along it: this is the `increase` of their AccessibleModality.
-- (T2) The local frontier is known.  Truncation of a local type is
--      injective in the cut, so equal views mean equal projected cuts: at
--      every world p knows exactly how far its own timeline has run, and
--      therefore every fact about its own frontier — receiving is knowing
--      it was received.  In this synchronous fragment the sender knows the
--      same of its sends; asynchrony is where that symmetry breaks
--      (AsyncKnowledge.agda, Y-5 and Y-6).
-- (T3) Why AccessibleModality itself cannot be instantiated: its carrier is
--      E : K → Set → Set, but Kripke knowledge is indexed by worlds,
--      E : K → (World → Set) → (World → Set).  IndexedAccessible below is
--      the same record with that one change; the choreographic frame
--      instantiates it with every law holding by `refl`.
open import ResourceAlgebra.Core

module Choreographic.Transport (R : ResourceAlgebra) where

open import ResourceAlgebra.Prelude
open import Choreographic.Party
open import Choreographic.Global     R
open import Choreographic.Local      R
open import Choreographic.Projection R
open import Choreographic.Kripke     R
open import EpistemicTypes.Access using (Preorder)
open ResourceAlgebra R

----------------------------------------------------------------------
-- (T2a) Truncating a local type is injective in the cut.
-- Injectivity of the local constructors, via projections (matching `refl`
-- on `send q g L ≡ send q g L'` would need K to discharge g ≡ g on an
-- abstract Grade; projections need nothing).
-- Return the left or right branch of a choice respectively, the sole
-- continuation of send/recv, or end for end.
left right : Local → Local
left  end                = end
left  (send _ _ L)       = L
left  (recv _ _ L)       = L
left  (select _ _ L₁ _)  = L₁
left  (branch _ _ L₁ _)  = L₁
right end                = end
right (send _ _ L)       = L
right (recv _ _ L)       = L
right (select _ _ _ L₂)  = L₂
right (branch _ _ _ L₂)  = L₂

send-inj : ∀ {q g L L'} → send q g L ≡ send q g L' → L ≡ L'
send-inj = cong left

recv-inj : ∀ {q g L L'} → recv q g L ≡ recv q g L' → L ≡ L'
recv-inj = cong left

select-inj₁ : ∀ {q g L₁ L₂ L₁' L₂'} → select q g L₁ L₂ ≡ select q g L₁' L₂' → L₁ ≡ L₁'
select-inj₁ = cong left

select-inj₂ : ∀ {q g L₁ L₂ L₁' L₂'} → select q g L₁ L₂ ≡ select q g L₁' L₂' → L₂ ≡ L₂'
select-inj₂ = cong right

branch-inj₁ : ∀ {q g L₁ L₂ L₁' L₂'} → branch q g L₁ L₂ ≡ branch q g L₁' L₂' → L₁ ≡ L₁'
branch-inj₁ = cong left

branch-inj₂ : ∀ {q g L₁ L₂ L₁' L₂'} → branch q g L₁ L₂ ≡ branch q g L₁' L₂' → L₂ ≡ L₂'
branch-inj₂ = cong right

-- A cut is recovered from its truncation: walk L and the truncation
-- together while they agree.  recover is by recursion on plain Local data
-- and recover-↾ matches one cut at a variable index, so the proof below
-- needs no constructor injectivity (no UnsupportedIndexedMatch under
-- --cubical-compatible).
recover : (L L' : Local) → LCut L
recover end _ = stop
recover (send q g L) end = stop
recover (send q g L) (send _ _ L') = cont-send (recover L L')
recover (send q g L) (recv _ _ _) = stop
recover (send q g L) (select _ _ _ _) = stop
recover (send q g L) (branch _ _ _ _) = stop
recover (recv q g L) end = stop
recover (recv q g L) (send _ _ _) = stop
recover (recv q g L) (recv _ _ L') = cont-recv (recover L L')
recover (recv q g L) (select _ _ _ _) = stop
recover (recv q g L) (branch _ _ _ _) = stop
recover (select q g L₁ L₂) end = stop
recover (select q g L₁ L₂) (send _ _ _) = stop
recover (select q g L₁ L₂) (recv _ _ _) = stop
recover (select q g L₁ L₂) (select _ _ L₁' L₂') = cont-select (recover L₁ L₁') (recover L₂ L₂')
recover (select q g L₁ L₂) (branch _ _ _ _) = stop
recover (branch q g L₁ L₂) end = stop
recover (branch q g L₁ L₂) (send _ _ _) = stop
recover (branch q g L₁ L₂) (recv _ _ _) = stop
recover (branch q g L₁ L₂) (select _ _ _ _) = stop
recover (branch q g L₁ L₂) (branch _ _ L₁' L₂') = cont-branch (recover L₁ L₁') (recover L₂ L₂')

recover-end : ∀ L → recover L end ≡ stop
recover-end end              = refl
recover-end (send _ _ _)     = refl
recover-end (recv _ _ _)     = refl
recover-end (select _ _ _ _) = refl
recover-end (branch _ _ _ _) = refl

recover-↾ : ∀ {L} (c : LCut L) → recover L (L ↾ₗ c) ≡ c
recover-↾ {L} stop              = recover-end L
recover-↾ (cont-send c)        = cong cont-send (recover-↾ c)
recover-↾ (cont-recv c)        = cong cont-recv (recover-↾ c)
recover-↾ (cont-select c₁ c₂)  = cong₂ cont-select (recover-↾ c₁) (recover-↾ c₂)
recover-↾ (cont-branch c₁ c₂)  = cong₂ cont-branch (recover-↾ c₁) (recover-↾ c₂)

-- Equal truncations of the same local type imply equal cuts.
-- Ledger T-1.
↾ₗ-injective : ∀ L (c c' : LCut L) → L ↾ₗ c ≡ L ↾ₗ c' → c ≡ c'
↾ₗ-injective L c c' e = trans (sym (recover-↾ c)) (trans (cong (recover L) e) (recover-↾ c'))

module Over (G : Global) where
  open Frame G

  ----------------------------------------------------------------------
  -- (T2b) The local frontier is known at every world, and p-accessibility
  -- is exactly sameness of the local frontier.
  -- Ledger T-2, T-3.
  knows-local-cut : ∀ p w → Knows p w (λ w' → cutproj p (cut w') ≡ cutproj p (cut w))
  knows-local-cut p w w' e =
    ↾ₗ-injective (proj p G) (cutproj p (cut w')) (cutproj p (cut w)) (sym e)

  -- Any fact about p's own frontier is known: receiving is knowing it was
  -- received (and, synchronously, sending is knowing it was sent).
  -- Ledger T-2.
  knows-local : ∀ p w (P : LCut (proj p G) → Set)
              → P (cutproj p (cut w)) → Knows p w (λ w' → P (cutproj p (cut w')))
  knows-local p w P h w' e = subst P (sym (knows-local-cut p w w' e)) h

  -- Equal projected cuts make the worlds indistinguishable to p.
  -- Ledger T-3.
  local-cut-determines : ∀ p {w w'} → cutproj p (cut w) ≡ cutproj p (cut w') → w ~[ p ] w'
  local-cut-determines p e = cong (proj p G ↾ₗ_) e

  ----------------------------------------------------------------------
  -- (T1) Party access: q sees at least what p sees.
  infix 4 _⊑_
  _⊑_ : Party → Party → Set
  p ⊑ q = ∀ w w' → w ~[ q ] w' → w ~[ p ] w'

  ⊑-refl : ∀ p → p ⊑ p
  ⊑-refl p w w' a = a

  ⊑-trans : ∀ {p q r} → p ⊑ q → q ⊑ r → p ⊑ r
  ⊑-trans pq qr w w' a = pq w w' (qr w w' a)

  -- Transport knowledge from p to q at the same world when q sees at
  -- least what p sees.
  -- Ledger T-4.
  knows-mono : ∀ {p q} w {φ} → p ⊑ q → Knows p w φ → Knows q w φ
  knows-mono w pq k w' a = k w' (pq w w' a)

  -- epistemic-types' Preorder, instantiated on parties.
  -- Ledger T-4.
  party-access : Preorder Party
  party-access = record { _≤κ_ = _⊑_ ; refl≤ = λ {p} → ⊑-refl p ; trans≤ = ⊑-trans }

  ----------------------------------------------------------------------
  -- (T3) AccessibleModality over world-indexed propositions.  Field for
  -- field the epistemic-types record, with E indexed by worlds.
  record IndexedAccessible (K : Set) (W : Set) : Set₁ where
    field
      E        : K → (W → Set) → (W → Set)
      map      : ∀ {κ A B} → (∀ w → A w → B w) → ∀ w → E κ A w → E κ B w
      access   : Preorder K
    open Preorder access public
    field
      increase       : ∀ {κ κ' A} → κ ≤κ κ' → ∀ w → E κ A w → E κ' A w
      increase-refl  : ∀ {κ A} w (x : E κ A w) → increase refl≤ w x ≡ x
      increase-trans : ∀ {κ₀ κ₁ κ₂ A} (p : κ₀ ≤κ κ₁) (q : κ₁ ≤κ κ₂) w (x : E κ₀ A w)
                     → increase q w (increase p w x) ≡ increase (trans≤ p q) w x

  -- Knowledge in the choreographic frame is such a modality, lawfully, by refl.
  -- Ledger T-6.
  knowledge : IndexedAccessible Party World
  knowledge = record
    { E = λ κ φ w → Knows κ w φ
    ; map = λ f w k w' a → f w' (k w' a)
    ; access = party-access
    ; increase = λ pq w k → knows-mono w pq k
    ; increase-refl = λ w x → refl
    ; increase-trans = λ p q w x → refl
    }
