{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- Knowledge over asynchronous cuts (ladder increment I3a).
--
-- The frame is Kripke.agda's, with asynchronous worlds: causal cuts that
-- are consistent for every party.  Two worlds are p-indistinguishable when
-- p's view is the same.
--
--   (Y-4) What survives: p knows its own restricted grade, so holds a sound
--         warrant for it, and p knows its own frontier.
--   (Y-5) The receiver of a delivered message knows it was delivered, and
--         so that it was sent.
--   (Y-6) Its sender does not know it was received, at every world where
--         the receiver has done nothing since.  In the synchronous frame
--         the same proposition is a theorem: asynchrony is what separates
--         the two ends of a message.
open import ResourceAlgebra.Core

module Choreographic.AsyncKnowledge (R : ResourceAlgebra) where

open import ResourceAlgebra.Prelude
open import Choreographic.Party
open import Choreographic.Global     R
open import Choreographic.Local      R
open import Choreographic.Projection R
open import Choreographic.Async      R
open import Choreographic.Kripke     R using (module Frame; view)
open import Choreographic.Transport  R using (↾ₗ-injective)
open import EpistemicTypes.Warrant using (mkWarrant; SoundWarrant; soundWarrant)
open ResourceAlgebra R

-- Ledger Y-4.
module AFrame (G : Global) where

  -- An asynchronous world: a causal cut, consistent for every party.
  record AWorld : Set where
    constructor world
    field
      acut       : ACut G
      causal     : Causal acut
      consistent : ∀ p → AConsistent p acut
  open AWorld public

  infix 4 _~[_]_
  _~[_]_ : AWorld → Party → AWorld → Set
  w ~[ p ] w' = aview p G (acut w) ≡ aview p G (acut w')

  -- φ holds at every world with the same view for p, including w.
  AKnows : Party → AWorld → (AWorld → Set) → Set
  AKnows p w φ = ∀ w' → w ~[ p ] w' → φ w'

  aknows-factive : ∀ p w φ → AKnows p w φ → φ w
  aknows-factive p w φ k = k w refl

  -- epistemic-types' interface, as in Kripke.agda: the evidence is
  -- knowledge, and soundness is the reflexivity of the frame.
  -- Ledger Y-4.
  asound-warrant : (p : Party) (w : AWorld) (φ : AWorld → Set) → SoundWarrant Party p (φ w)
  asound-warrant p w φ = soundWarrant (mkWarrant (AKnows p w φ)) (aknows-factive p w φ)

  -- LOSS ⇒ WARRANT survives asynchrony: by akcut-loss, p's restricted grade
  -- is a function of p's view.
  -- Ledger Y-4.
  aknows-own-grade : ∀ p w → AKnows p w (λ w' → grade↾ₐ p G (acut w') ≡ grade↾ₐ p G (acut w))
  aknows-own-grade p w w' e =
    trans (akcut-loss p G (acut w') (causal w') (consistent w' p))
    (trans (cong lgrade (sym e))
           (sym (akcut-loss p G (acut w) (causal w) (consistent w p))))

  -- p knows exactly how far its own timeline has run.
  -- Ledger Y-4.
  aknows-local-cut : ∀ p w → AKnows p w (λ w' → acutproj p (acut w') ≡ acutproj p (acut w))
  aknows-local-cut p w w' e = ↾ₗ-injective (proj p G) (acutproj p (acut w')) (acutproj p (acut w)) (sym e)

----------------------------------------------------------------------
-- The first message of a protocol msg s r g G: delivered, or sent.  Each is
-- read off a cut of any type (…At), matching the cut at a variable index:
-- matching a cut of type ACut (msg s r g G) directly needs constructor
-- injectivity (UnsupportedIndexedMatch under --cubical-compatible).
DeliveredAt SentAt : ∀ {G} → ACut G → Set
DeliveredAt stop             = ⊥
DeliveredAt (dlv-msg _)      = ⊤
DeliveredAt (flt-msg _)      = ⊥
DeliveredAt (dlv-choice _ _) = ⊥
DeliveredAt (flt-choice _ _) = ⊥
SentAt stop             = ⊥
SentAt (dlv-msg _)      = ⊤
SentAt (flt-msg _)      = ⊤
SentAt (dlv-choice _ _) = ⊥
SentAt (flt-choice _ _) = ⊥

Delivered : ∀ {s r g G} → ACut (msg s r g G) → Set
Delivered κ = DeliveredAt κ

Sent : ∀ {s r g G} → ACut (msg s r g G) → Set
Sent κ = SentAt κ

delivered→sentAt : ∀ {G} (κ : ACut G) → DeliveredAt κ → SentAt κ
delivered→sentAt stop             ()
delivered→sentAt (dlv-msg _)      _  = tt
delivered→sentAt (flt-msg _)      ()
delivered→sentAt (dlv-choice _ _) ()
delivered→sentAt (flt-choice _ _) ()

delivered→sent : ∀ {s r g G} (κ : ACut (msg s r g G)) → Delivered κ → Sent κ
delivered→sent κ = delivered→sentAt κ

-- The same, for a synchronous cut, where the message is one event.
SDeliveredAt : ∀ {G} → Cut G → Set
SDeliveredAt stop              = ⊥
SDeliveredAt (cont-msg _)      = ⊤
SDeliveredAt (cont-choice _ _) = ⊥

SDelivered : ∀ {s r g G} → Cut (msg s r g G) → Set
SDelivered c = SDeliveredAt c

-- Which local types start with a receive, and which with a send.
RecvHead SendHead : Local → Set
RecvHead (recv _ _ _) = ⊤
RecvHead end              = ⊥
RecvHead (send _ _ _)     = ⊥
RecvHead (select _ _ _ _) = ⊥
RecvHead (branch _ _ _ _) = ⊥
SendHead (send _ _ _) = ⊤
SendHead end              = ⊥
SendHead (recv _ _ _)     = ⊥
SendHead (select _ _ _ _) = ⊥
SendHead (branch _ _ _ _) = ⊥

-- The first message, s → r, of an arbitrary protocol.
module Head (s r : Party) (g : Grade) (G : Global) (s≢r : s ≢ r) where
  open AFrame (msg s r g G)

  private
    -- The receiver's view tells a delivered message from one not delivered:
    -- delivered, it starts with the receive; otherwise it does not.  Each
    -- direction matches one cut at a variable index.
    RFirst : Global → Set
    RFirst end                  = ⊥
    RFirst (msg s' r' _ _)      = Σ (r ≢ s') (λ _ → r ≡ r')
    RFirst (choice _ _ _ _ _)   = ⊥

    recv-head : ∀ {s' r' g' L} (ρ : Role r s' r') (k : LCut L) → r ≢ s' → r ≡ r'
              → RecvHead (proj-msg ρ g' L ↾ₗ cutproj-msg ρ k)
    recv-head (sender e)     k ne _  = ⊥-elim (ne e)
    recv-head (receiver _ _) k _  _  = tt
    recv-head (outside _ ne) k _  e  = ⊥-elim (ne e)

    flt-no-recv : ∀ {s' r' g' L} (ρ : Role r s' r') (k : LCut L) → r ≢ s' → r ≡ r'
                → ¬ RecvHead (proj-msg ρ g' L ↾ₗ fltproj-msg ρ k)
    flt-no-recv (sender e)     k ne _ _ = ne e
    flt-no-recv (receiver _ _) k _  _ ()
    flt-no-recv (outside _ ne) k _  e _ = ne e

    dlv-recv : ∀ {G'} (κ : ACut G') → DeliveredAt κ → RFirst G' → RecvHead (aview r G' κ)
    dlv-recv stop             ()
    dlv-recv (dlv-msg c)      _  (ne , e) = recv-head (role r _ _) (acutproj r c) ne e
    dlv-recv (flt-msg _)      ()
    dlv-recv (dlv-choice _ _) ()
    dlv-recv (flt-choice _ _) ()

    recv-dlv : ∀ {G'} (κ : ACut G') → RFirst G' → RecvHead (aview r G' κ) → DeliveredAt κ
    recv-dlv stop             _        ()
    recv-dlv (dlv-msg _)      _        _ = tt
    recv-dlv (flt-msg c)      (ne , e) h = flt-no-recv (role r _ _) (acutproj r c) ne e h
    recv-dlv (dlv-choice _ _) ()
    recv-dlv (flt-choice _ _) ()

    r-first : RFirst (msg s r g G)
    r-first = (λ e → s≢r (sym e)) , refl

    r-delivered : (κ κ' : ACut (msg s r g G)) → Delivered κ
                → aview r (msg s r g G) κ ≡ aview r (msg s r g G) κ' → Delivered κ'
    r-delivered κ κ' d e = recv-dlv κ' r-first (subst RecvHead e (dlv-recv κ d r-first))

  -- Ledger Y-5.
  receiver-knows-delivered : ∀ w → Delivered (acut w) → AKnows r w (λ w' → Delivered (acut w'))
  receiver-knows-delivered w d w' e = r-delivered (acut w) (acut w') d e

  -- Ledger Y-5.
  receiver-knows-sent : ∀ w → Delivered (acut w) → AKnows r w (λ w' → Sent (acut w'))
  receiver-knows-sent w d w' e = delivered→sent (acut w') (receiver-knows-delivered w d w' e)

  --------------------------------------------------------------------
  -- The world where the first message is delivered and its receiver has
  -- done nothing since, and the world where it is still in flight.
  delivered-world in-flight-world : (c : ACut G) → Causal c → Quiet r c → (∀ p → AConsistent p c) → AWorld
  delivered-world c a q k = world (dlv-msg c) (dlv-msg a)   (λ p → dlv-msg (k p))
  in-flight-world c a q k = world (flt-msg c) (flt-msg a q) (λ p → flt-msg (k p))

  -- Every party but the receiver sees the two alike.
  -- Ledger Y-6.
  only-receiver-sees : ∀ p c a q k → p ≢ r → delivered-world c a q k ~[ p ] in-flight-world c a q k
  only-receiver-sees p c a q k ne = cong (proj p (msg s r g G) ↾ₗ_) (sym (flight-invisible p c ne))

  -- So the sender does not know its message was received.
  -- Ledger Y-6.
  sender-cannot-know-receipt : ∀ c a q k → ¬ AKnows s (delivered-world c a q k) (λ w' → Delivered (acut w'))
  sender-cannot-know-receipt c a q k K = K (in-flight-world c a q k) (only-receiver-sees s c a q k s≢r)

  --------------------------------------------------------------------
  -- The synchronous contrast: there the sender does know.
  private
    module S = Frame (msg s r g G)

    -- As for the receiver: delivered, the sender's view starts with the
    -- send; at the empty cut it is end.
    SFirst : Global → Set
    SFirst end                = ⊥
    SFirst (msg s' _ _ _)     = s ≡ s'
    SFirst (choice _ _ _ _ _) = ⊥

    send-head : ∀ {s' r' g' L} (ρ : Role s s' r') (k : LCut L) → s ≡ s'
              → SendHead (proj-msg ρ g' L ↾ₗ cutproj-msg ρ k)
    send-head (sender _)      k _ = tt
    send-head (receiver ne _) k e = ⊥-elim (ne e)
    send-head (outside ne _)  k e = ⊥-elim (ne e)

    dlv-send : ∀ {G'} (c : Cut G') → SDeliveredAt c → SFirst G' → SendHead (view s G' c)
    dlv-send stop              ()
    dlv-send (cont-msg c)      _ e = send-head (role s _ _) (cutproj s c) e
    dlv-send (cont-choice _ _) ()

    send-dlv : ∀ {G'} (c : Cut G') → SFirst G' → SendHead (view s G' c) → SDeliveredAt c
    send-dlv stop              _ ()
    send-dlv (cont-msg _)      _ _ = tt
    send-dlv (cont-choice _ _) ()

    s-delivered : (c c' : Cut (msg s r g G)) → SDelivered c
                → view s (msg s r g G) c ≡ view s (msg s r g G) c' → SDelivered c'
    s-delivered c c' d e = send-dlv c' refl (subst SendHead e (dlv-send c d refl))

  -- Ledger Y-6.
  sync-sender-knows-receipt : ∀ w → SDelivered (S.cut w) → S.Knows s w (λ w' → SDelivered (S.cut w'))
  sync-sender-knows-receipt w d w' e = s-delivered (S.cut w) (S.cut w') d e
