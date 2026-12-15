{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- Queues as data (ladder increment I3b; pre-registered in
-- docs/pre-registration-addendum-2026-12-15.adoc).  Ledger Y-9, Y-10, Y-13.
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
  quiet-log s stop stop stop _ stop = all-[]
  quiet-log s (dlv-msg {x} {y} {g} c) (dlv-msg a) (dlv-msg k) q (dlv-msg π)
    with quiet-dlv-msg (role r x y) (acutproj r c) q
  ... | ne , qc =
    subst AllFlt (sym (onChan-skip s r x y (dlv g) (log s r π) (λ e → ne (sym e))))
          (quiet-log s c a k qc π)
  quiet-log s (flt-msg {x} {y} {g} c) (flt-msg a qy) (flt-msg k) q (flt-msg π) =
    onChan-allflt s r x y g
      (quiet-log s c a k (quiet-flt-msg (role r x y) (acutproj r c) q (quiet-at c qy)) π)
  quiet-log s (dlv-choice {x} {y} {g} c₁ c₂) (dlv-choice a₁ a₂) (dlv-choice k₁ k₂ m) q (dlv-left π)
    with quiet-dlv-choice (role r x y) c₁ c₂ q m
  ... | ne , q₁ , _ =
    subst AllFlt (sym (onChan-skip s r x y (dlv g) (log s r π) (λ e → ne (sym e))))
          (quiet-log s c₁ a₁ k₁ q₁ π)
  quiet-log s (dlv-choice {x} {y} {g} c₁ c₂) (dlv-choice a₁ a₂) (dlv-choice k₁ k₂ m) q (dlv-right π)
    with quiet-dlv-choice (role r x y) c₁ c₂ q m
  ... | ne , _ , q₂ =
    subst AllFlt (sym (onChan-skip s r x y (dlv g) (log s r π) (λ e → ne (sym e))))
          (quiet-log s c₂ a₂ k₂ q₂ π)
  quiet-log s (flt-choice {x} {y} {g} c₁ c₂) (flt-choice a₁ a₂ qy₁ qy₂) (flt-choice k₁ k₂ m) q (flt-left π) =
    onChan-allflt s r x y g
      (quiet-log s c₁ a₁ k₁
        (fst (quiet-flt-choice (role r x y) c₁ c₂ q m (quiet-at c₁ qy₁) (quiet-at c₂ qy₂))) π)
  quiet-log s (flt-choice {x} {y} {g} c₁ c₂) (flt-choice a₁ a₂ qy₁ qy₂) (flt-choice k₁ k₂ m) q (flt-right π) =
    onChan-allflt s r x y g
      (quiet-log s c₂ a₂ k₂
        (snd (quiet-flt-choice (role r x y) c₁ c₂ q m (quiet-at c₁ qy₁) (quiet-at c₂ qy₂))) π)

----------------------------------------------------------------------
-- (Y-9) FIFO: for every causal cut consistent for r, along every run,
-- every channel into r is delivered* then in-flight*.

-- Ledger Y-9.
fifo : ∀ s r {G} (κ : ACut G) → Causal κ → AConsistent r κ → (π : Run κ) → FIFO (log s r π)
fifo s r stop stop stop stop = fifo-[]
fifo s r (dlv-msg {x} {y} {g} c) (dlv-msg a) (dlv-msg k) (dlv-msg π) =
  onChan-dlv s r x y g (fifo s r c a k π)
fifo s r (flt-msg {x} {y} {g} c) (flt-msg a qy) (flt-msg k) (flt-msg π) =
  onChan-flt s r x y g (λ e → quiet-log r s c a k (quiet-at c qy (sym e)) π) (fifo s r c a k π)
fifo s r (dlv-choice {x} {y} {g} c₁ c₂) (dlv-choice a₁ a₂) (dlv-choice k₁ k₂ m) (dlv-left π) =
  onChan-dlv s r x y g (fifo s r c₁ a₁ k₁ π)
fifo s r (dlv-choice {x} {y} {g} c₁ c₂) (dlv-choice a₁ a₂) (dlv-choice k₁ k₂ m) (dlv-right π) =
  onChan-dlv s r x y g (fifo s r c₂ a₂ k₂ π)
fifo s r (flt-choice {x} {y} {g} c₁ c₂) (flt-choice a₁ a₂ qy₁ qy₂) (flt-choice k₁ k₂ m) (flt-left π) =
  onChan-flt s r x y g (λ e → quiet-log r s c₁ a₁ k₁ (quiet-at c₁ qy₁ (sym e)) π) (fifo s r c₁ a₁ k₁ π)
fifo s r (flt-choice {x} {y} {g} c₁ c₂) (flt-choice a₁ a₂ qy₁ qy₂) (flt-choice k₁ k₂ m) (flt-right π) =
  onChan-flt s r x y g (λ e → quiet-log r s c₂ a₂ k₂ (quiet-at c₂ qy₂ (sym e)) π) (fifo s r c₂ a₂ k₂ π)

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

  -- Ledger Y-13.
  not-a-cut : ¬ Σ (ACut G) (λ κ → (acutproj 0 κ ≡ stop) × (acutproj 2 κ ≡ cont-send stop))
  not-a-cut (stop      , _  , ())
  not-a-cut (dlv-msg _ , () , _)
  not-a-cut (flt-msg _ , () , _)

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
