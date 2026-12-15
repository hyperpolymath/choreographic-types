{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
-- Ledger Y-14.
module FifoOvertake where
open import ResourceAlgebra.Prelude
open import ResourceAlgebra.Instances.MaxPlus
open import Choreographic.Global MaxPlus
open import Choreographic.Async  MaxPlus

-- Must fail: 0 sends 1 two messages; the first is still in flight while the
-- second has been received.  The second overtook the first on channel
-- (0, 1), so the cut is not causal: its receiver is not quiet after the
-- pending receive (AsyncQueue.fifo is the positive statement).
G : Global
G = msg 0 1 (val 1) (msg 0 1 (val 2) end)

overtaking : ACut G
overtaking = flt-msg (dlv-msg stop)

invalid : Causal overtaking
invalid = flt-msg (dlv-msg stop) refl
