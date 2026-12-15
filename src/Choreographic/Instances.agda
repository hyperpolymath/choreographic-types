{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
--
-- K-CUT-LOSS discharged at the three estate instances, plus one worked
-- protocol graded in each algebra (computed by the typechecker: TESTED).
module Choreographic.Instances where

open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Core
open import ResourceAlgebra.Instances.Loss    using (Loss; fin; inf)
open import ResourceAlgebra.Instances.MaxPlus using (MaxPlus; val; bot; Tropical)
open import ResourceAlgebra.Instances.HWM     using (HWM; hwm)
open import Choreographic.Party

import Choreographic.KCut
module KL = Choreographic.KCut Loss
module KM = Choreographic.KCut MaxPlus
module KH = Choreographic.KCut HWM

-- The three discharges, by name.
-- Ledger K-6.
kcut-loss-Loss    = KL.kcut-loss
-- Ledger K-6.
kcut-loss-MaxPlus = KM.kcut-loss
-- Ledger K-6.
kcut-loss-HWM     = KH.kcut-loss

----------------------------------------------------------------------
-- A worked protocol.  Parties: 0 (client), 1 (broker), 2 (server).
--   0 → 1 : a . 1 → 2 : b . 0 → 2 chooses { 2 → 1 : c . end  |  2 → 1 : c . end }
-- Party 1 is outside the choice; both branches project identically for 1
-- (recv from 2 at grade c), so 1's projection is plain-mergeable.
module Worked (R : ResourceAlgebra) (a b c : ResourceAlgebra.Grade R) where
  open ResourceAlgebra R
  open import Choreographic.Global     R
  open import Choreographic.Local      R
  open import Choreographic.Projection R
  open import Choreographic.KCut       R

  G : Global
  G = msg 0 1 a (msg 1 2 b (choice 0 2 𝟙 (msg 2 1 c end) (msg 2 1 c end)))

  -- Ledger P-4.
  projectable-1 : Projectable 1 G
  projectable-1 = msg (msg (choice (msg end) (msg end) refl))

  -- Cut after the broker has forwarded, before the server answers.
  c₁ : Cut G
  c₁ = cont-msg (cont-msg (cont-choice stop stop))

  -- Ledger P-4.
  consistent-1 : Consistent 1 c₁
  consistent-1 = cont-msg (cont-msg (cont-choice stop stop refl))

  -- The keystone at this cut, for the broker.
  -- Ledger P-4.
  broker-cut : grade↾ 1 (G ↾ c₁) ≡ lgrade (proj 1 G ↾ₗ cutproj 1 c₁)
  broker-cut = kcut-loss 1 G c₁ consistent-1

-- Concrete readings (TESTED by evaluation).  The broker's projection is
-- recv 0 a (send 2 b (recv 2 c end)); at the cut c₁ only a and b remain.
module _ where
  open import Choreographic.Global Loss
  private module W = Worked Loss (fin 1) (fin 2) (fin 5)

  -- Ledger P-1.
  loss-broker : grade↾ 1 W.G ≡ fin 8
  loss-broker = refl

  -- Ledger P-1.
  loss-broker-cut : grade↾ 1 (W.G ↾ W.c₁) ≡ fin 3
  loss-broker-cut = refl

module _ where
  open import Choreographic.Global MaxPlus
  private module W = Worked MaxPlus (val 1) (val 2) (val 5)

  -- Ledger P-2.
  maxplus-broker : grade↾ 1 W.G ≡ val 8
  maxplus-broker = refl

-- Occupancy: peaks 1, 2 and 5 with nothing held between them reach 5, not 8.
module _ where
  open import Choreographic.Global HWM
  open import ResourceAlgebra.Instances.HWM using (peak)
  private module W = Worked HWM (hwm 1 0 z≤n) (hwm 2 0 z≤n) (hwm 5 0 z≤n)

  -- Ledger P-3.
  hwm-broker : peak (grade↾ 1 W.G) ≡ 5
  hwm-broker = refl

  -- Ledger P-3.
  hwm-broker-cut : peak (grade↾ 1 (W.G ↾ W.c₁)) ≡ 2
  hwm-broker-cut = refl

----------------------------------------------------------------------
-- K-CUT-WARRANT (bound form) discharged at the three instances.
import Choreographic.Bound
open import ResourceAlgebra.Instances.Loss    using (Loss-ordered; _⊓g_)
open import ResourceAlgebra.Instances.MaxPlus using (MaxPlus-ordered)
open import ResourceAlgebra.Instances.HWM     using (HWM-ordered)

module BH = Choreographic.Bound HWM     HWM-ordered
module BL = Choreographic.Bound Loss    Loss-ordered
module BM = Choreographic.Bound MaxPlus MaxPlus-ordered

-- HWM: the sequence unit is the least grade, so every type qualifies and
-- the restricted (occupancy) grade is a known lower bound on the global one.
-- Ledger W-6.
kcut-warrant-HWM = λ G p w → BH.knows-lower-bound G p (BH.each-of (ResourceAlgebra.𝟘-least HWM) G) w

-- Loss: the sequence unit fin 0 is the GREATEST grade in the absorption
-- order, so the bound runs the other way: the global loss is below the
-- restricted loss in ≼, i.e. numerically p's view accounts for no more loss
-- than the global total.
loss-unit-greatest : ∀ g → ResourceAlgebra._≼_ Loss g (fin 0)
loss-unit-greatest (fin m) = cong fin (min-zeroʳ m)
loss-unit-greatest inf     = refl

-- Ledger W-6.
kcut-warrant-Loss = λ G p w → BL.knows-upper-bound G p (BL.each-of loss-unit-greatest G) w

-- MaxPlus: val 0 is below every val n, but not below bot (−∞, the absent
-- branch).  The discharge therefore takes bot-freeness of G as a hypothesis.
maxplus-val-least : ∀ n → ResourceAlgebra._≼_ MaxPlus (val 0) (val n)
maxplus-val-least n = refl

-- Ledger W-6.
kcut-warrant-MaxPlus = λ G p (botfree : BM.Each (ResourceAlgebra._≼_ MaxPlus (val 0)) G) w →
  BM.knows-lower-bound G p botfree w

----------------------------------------------------------------------
-- The type cannot determine the global grade: two worlds party 2 cannot
-- tell apart with different global grades.  (TESTED by evaluation.)
-- Ledger W-7.
module Witness where
  open import Choreographic.Global     MaxPlus
  open import Choreographic.Projection MaxPlus
  open import Choreographic.Kripke     MaxPlus

  G : Global
  G = msg 0 1 (val 1) (msg 0 1 (val 1) end)

  open Frame G

  w₁ w₂ : World
  w₁ = cont-msg stop            , λ _ → cont-msg stop
  w₂ = cont-msg (cont-msg stop) , λ _ → cont-msg (cont-msg stop)

  indistinguishable : w₁ ~[ 2 ] w₂
  indistinguishable = refl

  grades-differ : grade (G ↾ cut w₁) ≢ grade (G ↾ cut w₂)
  grades-differ ()

  -- Yet the bound is known at w₁ and covers w₂.
  bound-at-w₂ : ResourceAlgebra._≼_ MaxPlus (grade↾ 2 (G ↾ cut w₁)) (grade (G ↾ cut w₂))
  bound-at-w₂ = kcut-warrant-MaxPlus G 2 botfree w₁ w₂ indistinguishable
    where
    botfree : BM.Each (ResourceAlgebra._≼_ MaxPlus (val 0)) G
    botfree = BM.msg refl (BM.msg refl BM.end)

----------------------------------------------------------------------
open import Choreographic.Swap using ()
-- Transport, on the same witness protocol (0 → 1 twice; 2 silent).
module TransportWitness where
  open import Choreographic.Global     MaxPlus
  open import Choreographic.Local      MaxPlus
  open import Choreographic.Projection MaxPlus
  open import Choreographic.Kripke     MaxPlus
  open import Choreographic.Transport  MaxPlus
  open Witness using (G; w₁; w₂)
  open Frame G
  open Over G

  -- A party that takes no part sees nothing, so every party sees at least
  -- what it sees: it is below everyone in the access preorder.
  end-cut : ∀ (c : LCut end) → end ↾ₗ c ≡ end
  end-cut stop = refl

  -- Ledger T-5.
  silent-⊑ : ∀ q → 2 ⊑ q
  silent-⊑ q w w' _ = trans (end-cut (cutproj 2 (cut w))) (sym (end-cut (cutproj 2 (cut w'))))

  -- Receiving is knowing it was received: at w₂ party 1 knows both messages
  -- have reached it ...
  -- Ledger T-2.
  receiver-knows : Knows 1 w₂ (λ w' → cutproj 1 (cut w') ≡ cont-recv (cont-recv stop))
  receiver-knows = knows-local-cut 1 w₂

  -- ... and, synchronously, the sender knows both were sent.  Asynchrony
  -- (send without receipt) is where this symmetry breaks: AsyncWitness
  -- below, Y-6.
  -- Ledger T-2.
  sender-knows : Knows 0 w₂ (λ w' → cutproj 0 (cut w') ≡ cont-send (cont-send stop))
  sender-knows = knows-local-cut 0 w₂

  -- What the silent party inherits by monotonicity is only what it could
  -- already know: knowledge flows UP the preorder, never down.
  -- Ledger T-5.
  inherited : Knows 1 w₂ (λ w' → cutproj 2 (cut w') ≡ cutproj 2 (cut w₂))
  inherited = knows-mono w₂ (silent-⊑ 1) (knows-local-cut 2 w₂)

  -- The negative half: party 2 does not see at least what party 1 sees.
  -- 2 cannot tell w₁ from w₂ (it takes no part), but 1 has received one
  -- message at w₁ and two at w₂, so its views differ.
  -- Ledger T-5.
  1-not-⊑-2 : ¬ (1 ⊑ 2)
  1-not-⊑-2 h with h w₁ w₂ Witness.indistinguishable
  ... | ()

----------------------------------------------------------------------
-- The two-thread diamond (Swap.agda) at the instances.  Loss and MaxPlus
-- sequence commutatively, so their global grades swap; the high-water
-- mark does not: "allocate 2 and release it, then allocate 3 and hold"
-- peaks at 3, the other order at 5.  Every endpoint's view is the same
-- either way (swap-proj), so the difference is invisible locally.
module Diamond where
  open import ResourceAlgebra.Instances.HWM using (peak; _⊗h_)

  a b : ResourceAlgebra.Grade HWM
  a = hwm 2 0 z≤n           -- allocate 2, release it
  b = hwm 3 3 (s≤s (s≤s (s≤s z≤n)))   -- allocate 3, hold it

  -- Ledger A-3.
  hwm-order-sensitive : peak (a ⊗h b) ≢ peak (b ⊗h a)
  hwm-order-sensitive ()

  -- Ledger A-2.
  loss-commutes : ∀ g g' → ResourceAlgebra._⊗_ Loss g g' ≡ ResourceAlgebra._⊗_ Loss g' g
  loss-commutes (fin m) (fin n) = cong fin (+-comm m n)
  loss-commutes (fin _) inf     = refl
  loss-commutes inf     (fin _) = refl
  loss-commutes inf     inf     = refl

  -- Ledger A-2.
  maxplus-commutes : ∀ g g' → ResourceAlgebra._⊗_ MaxPlus g g' ≡ ResourceAlgebra._⊗_ MaxPlus g' g
  maxplus-commutes (val m) (val n) = cong val (+-comm m n)
  maxplus-commutes (val _) bot     = refl
  maxplus-commutes bot     (val _) = refl
  maxplus-commutes bot     bot     = refl

----------------------------------------------------------------------
-- Two declarations of applications/rapidnj-two-thread.agda that cannot be
-- discharged as typed, shown unsatisfiable rather than reshaped.
-- Ledger A-7.
module NoTransportLoss where
  open import Choreographic.Global     MaxPlus
  open import Choreographic.Local      MaxPlus
  open import Choreographic.Projection MaxPlus

  -- `transportLoss : Role → Grade → Grade` presumes the local grade is a
  -- function of the global grade.  Two states with global grade val 1 give
  -- party 0 local grades val 1 and val 0.
  s t : Global
  s = msg 0 1 (val 1) end
  t = msg 2 3 (val 1) end

  same-global : grade s ≡ grade t
  same-global = refl

  no-such-function : ¬ (Σ (Tropical → Tropical) (λ f → ∀ u → lgrade (proj 0 u) ≡ f (grade u)))
  no-such-function (f , h) = absurd (trans (h s) (sym (h t)))
    where
    absurd : lgrade (proj 0 s) ≡ lgrade (proj 0 t) → ⊥
    absurd ()

-- Ledger A-8.
module GradeNotStateInvariant where
  open import Choreographic.Global      HWM
  open import Choreographic.Projection  HWM
  open import Choreographic.Operational HWM
  open import Choreographic.Swap        HWM using (swap-proj; disjoint)
  open import ResourceAlgebra.Instances.HWM using (peak)
  open Diamond using (a; b)

  -- `globalGradeRespectsStateEq` fails for occupancy: these two states are
  -- projection-equivalent (independent interactions swapped), yet their
  -- global peaks are 3 and 5.  For occupancy, StateEq must be finer than
  -- swap-equivalence — the prediction recorded in the addendum.
  s t : Global
  s = msg 0 1 a (msg 2 3 b end)
  t = msg 2 3 b (msg 0 1 a end)

  equivalent : StateEq s t
  equivalent p = swap-proj (disjoint (λ ()) (λ ()) (λ ()) (λ ())) p a b end
  grades-differ : peak (grade s) ≢ peak (grade t)
  grades-differ ()

----------------------------------------------------------------------
-- Asynchrony (Async.agda, AsyncKnowledge.agda, AsyncBound.agda).
import Choreographic.Async
import Choreographic.AsyncBound
module AL = Choreographic.Async Loss
module AM = Choreographic.Async MaxPlus
module AH = Choreographic.Async HWM

-- Ledger Y-2.
akcut-loss-Loss    = AL.akcut-loss
-- Ledger Y-2.
akcut-loss-MaxPlus = AM.akcut-loss
-- Ledger Y-2.
akcut-loss-HWM     = AH.akcut-loss

module YH = Choreographic.AsyncBound HWM     HWM-ordered
module YL = Choreographic.AsyncBound Loss    Loss-ordered
module YM = Choreographic.AsyncBound MaxPlus MaxPlus-ordered

-- The bound against the sent-so-far grade, discharged as W-6 is: HWM and
-- MaxPlus (bot-free) from below, Loss from above.
-- Ledger Y-7.
async-warrant-HWM = λ G p w → YH.aknows-lower-bound G p (BH.each-of (ResourceAlgebra.𝟘-least HWM) G) w

-- Ledger Y-7.
async-warrant-Loss = λ G p w → YL.aknows-upper-bound G p (BL.each-of loss-unit-greatest G) w

-- Ledger Y-7.
async-warrant-MaxPlus = λ G p (botfree : BM.Each (ResourceAlgebra._≼_ MaxPlus (val 0)) G) w →
  YM.aknows-lower-bound G p botfree w

-- The first message of the witness protocol (0 → 1 twice), delivered and
-- still in flight.  (TESTED by evaluation.)
module AsyncWitness where
  open import Choreographic.Global         MaxPlus
  open import Choreographic.Async          MaxPlus
  open import Choreographic.AsyncKnowledge MaxPlus
  open Witness using (G)
  open AFrame G

  delivered in-flight : AWorld
  delivered = world (dlv-msg stop) (dlv-msg stop)      (λ _ → dlv-msg stop)
  in-flight = world (flt-msg stop) (flt-msg stop refl) (λ _ → flt-msg stop)

  -- The sender sees no difference ...
  -- Ledger Y-6.
  sender-blind : delivered ~[ 0 ] in-flight
  sender-blind = refl

  -- ... the receiver does.
  -- Ledger Y-6.
  receiver-sees : ¬ (delivered ~[ 1 ] in-flight)
  receiver-sees ()

  -- So the sender does not know its first message arrived.
  -- Ledger Y-6.
  sender-cannot-know : ¬ AKnows 0 delivered (λ w' → Delivered (acut w'))
  sender-cannot-know =
    Head.sender-cannot-know-receipt 0 1 (val 1) (msg 0 1 (val 1) end) (λ ()) stop stop refl (λ _ → stop)

-- A reply restores the knowledge: 0 → 1 : a, then 1 → 0 : b.  Once the
-- reply has been received, 0 knows its message was delivered: a reply could
-- only have been sent by a receiver that had acted.  A reply still in flight
-- is not enough.
-- Ledger Y-8.
module Acknowledgement (R : ResourceAlgebra) (a b : ResourceAlgebra.Grade R) where
  open import Choreographic.Global         R
  open import Choreographic.Local          R
  open import Choreographic.Async          R
  open import Choreographic.AsyncKnowledge R
  open import Choreographic.Projection     R using (proj-msg; cutproj-msg)

  G : Global
  G = msg 0 1 a (msg 1 0 b end)

  open AFrame G

  acknowledged replied unreceived : AWorld
  -- Both messages delivered.
  acknowledged = world (dlv-msg (dlv-msg stop)) (dlv-msg (dlv-msg stop))      (λ _ → dlv-msg (dlv-msg stop))
  -- The first delivered, the reply in flight.
  replied      = world (dlv-msg (flt-msg stop)) (dlv-msg (flt-msg stop refl)) (λ _ → dlv-msg (flt-msg stop))
  -- The first still in flight.
  unreceived   = world (flt-msg stop)           (flt-msg stop refl)           (λ _ → flt-msg stop)

  private
    -- Every world 0 cannot tell from `acknowledged` has the first message
    -- delivered.  0's view there is a send followed by a receive.  A world
    -- with the first message in flight shows 0 that receive only if the
    -- reply was sent, and then its sender, 1, is not quiet: not causal.
    -- Stated for any protocol of this shape, and proved by matching one cut
    -- at a time at a variable index (no constructor injectivity, so no
    -- UnsupportedIndexedMatch under --cubical-compatible).
    SendRecv : Local → Set
    SendRecv (send _ _ L)     = RecvHead L
    SendRecv end              = ⊥
    SendRecv (recv _ _ _)     = ⊥
    SendRecv (select _ _ _ _) = ⊥
    SendRecv (branch _ _ _ _) = ⊥

    Reply Shape : Global → Set
    Reply end                  = ⊥
    Reply (msg x y _ _)        = Σ (1 ≡ x) (λ _ → 0 ≡ y)
    Reply (choice _ _ _ _ _)   = ⊥
    Shape end                  = ⊥
    Shape (msg x y _ G')       = Σ (0 ≡ x) (λ _ → Σ (1 ≡ y) (λ _ → Reply G'))
    Shape (choice _ _ _ _ _)   = ⊥

    flt-sendrecv : ∀ {x y g L} (ρ : Role 0 x y) (k : LCut L) → 0 ≡ x
                 → SendRecv (proj-msg ρ g L ↾ₗ fltproj-msg ρ k) → RecvHead (L ↾ₗ k)
    flt-sendrecv (sender _)      k _ h = h
    flt-sendrecv (receiver ne _) k e _ = ⊥-elim (ne e)
    flt-sendrecv (outside ne _)  k e _ = ⊥-elim (ne e)

    -- The reply's sender has acted once 0's view shows the reply.
    sender-acted : ∀ {x y g L} (ρ : Role 1 x y) (k : LCut L) → 1 ≡ x → cutproj-msg {g = g} ρ k ≢ stop
    sender-acted (sender _)      k _ ()
    sender-acted (receiver ne _) k e _ = ne e
    sender-acted (outside ne _)  k e _ = ne e

    sender-acted-flt : ∀ {x y g L} (ρ : Role 1 x y) (k : LCut L) → 1 ≡ x → fltproj-msg {g = g} ρ k ≢ stop
    sender-acted-flt (sender _)      k _ ()
    sender-acted-flt (receiver ne _) k e _ = ne e
    sender-acted-flt (outside ne _)  k e _ = ne e

    no-reply : ∀ {G'} (c : ACut G') → Reply G' → acutproj 1 c ≡ stop → ¬ RecvHead (aview 0 G' c)
    no-reply stop                    _       _ ()
    no-reply (dlv-msg c)             (e , _) q _ = sender-acted (role 1 _ _) (acutproj 1 c) e q
    no-reply (flt-msg c)             (e , _) q _ = sender-acted-flt (role 1 _ _) (acutproj 1 c) e q
    no-reply (dlv-choice _ _)        ()
    no-reply (flt-choice _ _)        ()

    ack-gen : ∀ {G'} (κ : ACut G') → Causal κ → Shape G' → SendRecv (aview 0 G' κ) → DeliveredAt κ
    ack-gen stop             _ _ ()
    ack-gen (dlv-msg _)      _ _ _ = tt
    ack-gen (flt-msg c)      a (e₀ , e₁ , r) h =
      no-reply c r (quiet-at c (snd (causal-inv a)) e₁) (flt-sendrecv (role 0 _ _) (acutproj 0 c) e₀ h)
    ack-gen (dlv-choice _ _) _ ()
    ack-gen (flt-choice _ _) _ ()

    ack : (κ : ACut G) → Causal κ → aview 0 G (acut acknowledged) ≡ aview 0 G κ → Delivered κ
    ack κ a e = ack-gen κ a (refl , refl , refl , refl) (subst SendRecv e tt)

  -- Ledger Y-8.
  reply-gives-knowledge : AKnows 0 acknowledged (λ w' → Delivered (acut w'))
  reply-gives-knowledge w' e = ack (acut w') (causal w') e

  -- Ledger Y-8.
  reply-in-flight-is-not-enough : ¬ AKnows 0 replied (λ w' → Delivered (acut w'))
  reply-in-flight-is-not-enough K = K unreceived refl

----------------------------------------------------------------------
-- K-CUT-LOSS transported along morphisms (KCutTransport.agda), at the
-- maps resource-algebra's Morphism.agda provides.
import Choreographic.KCutTransport
open import ResourceAlgebra.Morphism using (zero-test-hom; support-hom; peak-lax)

module TLM = Choreographic.KCutTransport Loss MaxPlus
module THM = Choreographic.KCutTransport HWM  MaxPlus

-- Strict, Loss → MaxPlus: both strict maps resource-algebra classifies.
-- Ledger KM-6.
kcut-loss-support   = TLM.Strict.kcut-loss-hom support-hom
-- Ledger KM-6.
kcut-loss-zero-test = TLM.Strict.kcut-loss-hom zero-test-hom

-- Lax, HWM → MaxPlus: occupancy peak against summed cost.
-- Ledger KM-6.
kcut-loss-peak = THM.Lax.kcut-loss-lax peak-lax MaxPlus-ordered

-- The lax bound is not an equality: for the worked broker the peak of the
-- occupancy is 5, the summed cost of the same protocol 8 (TESTED).
module _ where
  open import ResourceAlgebra.Instances.HWM using (peak)
  open THM.Lax peak-lax MaxPlus-ordered using (gmap)
  open import Choreographic.Global HWM     as GH using ()
  open import Choreographic.Global MaxPlus as GM using ()
  private module W = Worked HWM (hwm 1 0 z≤n) (hwm 2 0 z≤n) (hwm 5 0 z≤n)

  -- Ledger KM-7.
  peak-broker-mapped : val (peak (GH.grade↾ 1 W.G)) ≡ val 5
  peak-broker-mapped = refl

  -- Ledger KM-7.
  peak-broker-target : GM.grade↾ 1 (gmap W.G) ≡ val 8
  peak-broker-target = refl

----------------------------------------------------------------------
-- Queues as data (I3b), at the three instances.
import Choreographic.AsyncQueue
module QL = Choreographic.AsyncQueue Loss
module QM = Choreographic.AsyncQueue MaxPlus
module QH = Choreographic.AsyncQueue HWM

-- Ledger Y-9.
fifo-Loss    = QL.fifo
-- Ledger Y-9.
fifo-MaxPlus = QM.fifo
-- Ledger Y-9.
fifo-HWM     = QH.fifo

-- Ledger Y-10.
channel-split-Loss    = QL.channel-split
-- Ledger Y-10.
channel-split-MaxPlus = QM.channel-split
-- Ledger Y-10.
channel-split-HWM     = QH.channel-split

-- Ledger Y-11.
noqueue-grade-Loss    = QL.noqueue-grade
-- Ledger Y-11.
noqueue-grade-MaxPlus = QM.noqueue-grade
-- Ledger Y-11.
noqueue-grade-HWM     = QH.noqueue-grade

-- The charging rule is forced, with a concrete grade ≢ 𝟙 in each algebra.
module _ where
  open import ResourceAlgebra.Instances.HWM using (peak)

  hwm1≢𝟙 : hwm 1 0 z≤n ≢ hwm 0 0 z≤n
  hwm1≢𝟙 e with cong peak e
  ... | ()

  module CL = QL.ChargeForced (fin 1)        (λ ())
  module CM = QM.ChargeForced (val 1)        (λ ())
  module CH = QH.ChargeForced (hwm 1 0 z≤n)  hwm1≢𝟙

  -- Ledger Y-12.
  at-send-breaks-Loss    = CL.at-send-breaks
  -- Ledger Y-12.
  at-send-breaks-MaxPlus = CM.at-send-breaks
  -- Ledger Y-12.
  at-send-breaks-HWM     = CH.at-send-breaks
  -- Ledger Y-12.
  at-receipt-breaks-Loss    = CL.at-receipt-breaks
  -- Ledger Y-12.
  at-receipt-breaks-MaxPlus = CM.at-receipt-breaks
  -- Ledger Y-12.
  at-receipt-breaks-HWM     = CH.at-receipt-breaks

-- A queue, computed (TESTED by evaluation).  In 0 → 1 : 1 . 2 → 1 : 5 .
-- 0 → 1 : 2, with the first two delivered and the last in flight, channel
-- (0, 1) has received val 1 and queues val 2; channel (2, 1) is drained.
module QueueWitness where
  open import Choreographic.Global MaxPlus
  open import Choreographic.Async  MaxPlus
  open QM using (Run; stop; dlv-msg; flt-msg; log; sent; received; queue; dlv; flt; _∷_; []; _×_)

  G : Global
  G = msg 0 1 (val 1) (msg 2 1 (val 5) (msg 0 1 (val 2) end))

  κ : ACut G
  κ = dlv-msg (dlv-msg (flt-msg stop))

  π : Run κ
  π = dlv-msg (dlv-msg (flt-msg stop))

  -- Ledger Y-10.
  channel-01 : log 0 1 π ≡ dlv (val 1) ∷ flt (val 2) ∷ []
  channel-01 = refl

  -- Ledger Y-10.
  queue-01 : (received (log 0 1 π) ≡ val 1 ∷ []) × (queue (log 0 1 π) ≡ val 2 ∷ [])
  queue-01 = refl , refl

  -- Ledger Y-10.
  queue-21 : (sent (log 2 1 π) ≡ val 5 ∷ []) × (queue (log 2 1 π) ≡ [])
  queue-21 = refl , refl
