{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
-- Ledger Y-14.
module ReceiveWithoutSend where
open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Instances.MaxPlus
open import Choreographic.Global     MaxPlus
open import Choreographic.Local      MaxPlus
open import Choreographic.Async      MaxPlus
open import Choreographic.AsyncQueue MaxPlus using (_×_)

-- Must fail: a cut where 1 has received 0's message but 0 has not sent it.
-- The only cut that gives 1 the receive is the delivered one, and there 0's
-- local cut holds the send (AsyncQueue.channel-split is the positive
-- statement: every receive has its send).
G : Global
G = msg 0 1 (val 1) end

invalid : Σ (ACut G) (λ κ → (acutproj 0 κ ≡ stop) × (acutproj 1 κ ≡ cont-recv stop))
invalid = dlv-msg stop , refl , refl
