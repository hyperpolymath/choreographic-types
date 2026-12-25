{-# OPTIONS --safe --without-K --cubical-compatible --exact-split --no-sized-types --no-guardedness #-}
-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
-- Checking this module checks the whole development.
-- Ledger E-4.
module Choreographic.All where

import Choreographic.Party
import Choreographic.Instances          -- instantiates Global/Local/Projection/KCut/Kripke/Bound/Transport/KCutTransport
import Choreographic.Swap               -- (parametric; instantiated in Instances.Diamond)
import Choreographic.Operational        -- (parametric; instantiated in Instances.GradeNotStateInvariant)
import Choreographic.Progress           -- (parametric; progress of Step and its limit at choice)
import Choreographic.AsyncStep          -- (parametric; send and receive as separate steps)
import Choreographic.AsyncQueueSem      -- (parametric; per-channel queue semantics and its relation to AsyncStep)
import Choreographic.AsyncFlush         -- (parametric; when flushing gives a synchronous state)
import Choreographic.AsyncConfluence    -- (parametric; confluence and unique normal forms of AStep)
import Choreographic.Async              -- (parametric; instantiated in Instances, with AsyncKnowledge
import Choreographic.AsyncKnowledge     --  and AsyncBound)
import Choreographic.AsyncBound
import Choreographic.AsyncQueue         -- (parametric; queues as data, I3b)
import Choreographic.PartialRecovery
import Choreographic.Base.RoleGraded
import Choreographic.Base.EchoProjection
import Choreographic.WarrantClaim
import Choreographic.GradingSemantics
import Choreographic.Independent2
