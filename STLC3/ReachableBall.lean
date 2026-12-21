/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RunBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace System
open Hierarchy.Family

/-- In dimension three, small-time local controllability implies a
uniform centered power ball in the actual reachable set at every
sufficiently small time. -/
theorem STLC.powerBall {m : ℕ} {X : System m} (hst : X.STLC) (hX : X.drift 0 = 0) :
    X.PowerBall := by
  by_contra hf
  obtain ⟨F,H,J,_,hr,ht,h⟩ := forced_runs hX hst hf
  obtain ⟨C,hC⟩ := no_runs H hr
  obtain ⟨E,hE⟩ := no_runs J ht
  obtain ⟨M,hM,hM'⟩ := (hC.and hE).exists
  obtain ⟨B,hB,hB',hR⟩ := (hM.and (hM'.and (h C E M))).exists
  obtain ⟨K,hK,hK',hk⟩ := (hB.and (hB'.and (eventually_ge_atTop 1))).exists
  exact (hR K 1 (1/2) 0 2 hk one_pos (by norm_num) (by norm_num) le_rfl).elim
    (hK _ _ _ _) (hK' _ _ _ _)

end System

end STLC3
