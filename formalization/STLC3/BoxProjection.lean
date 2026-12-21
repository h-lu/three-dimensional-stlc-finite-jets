/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProjectMagnitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace FastSector
open MonotoneChart Turn Crossing
variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
    {u v w : Plane} {q : State} {p r : State → ℝ} {c : ℝ}

variable {U V : Direction F X} {a b : FastLabel F X}

namespace Box
variable (D : Box U a)
open Tame.Preparation Scale


def π := Crossing.plane D.D.Y.T D.D.Y.A

lemma analytic : AnalyticAt ℝ D.π 0 := plane_an D.first.analytic D.second.analytic

lemma vertical : fderiv ℝ D.π 0 (F.point 0 1) = 0 := D.first.flat_pair D.second

lemma area : Turn.area F (fderiv ℝ D.π 0) ≠ 0 :=
  (D.first.area_pair D.second).trans_ne D.wedge_ne

lemma derivative : ∀ᶠ q in 𝓝 (0:State), fderiv ℝ D.π q = D.D.proj q := by
  filter_upwards [D.D.Y.time.eventually_analyticAt,D.D.Y.axis.eventually_analyticAt,
    D.D.proj_eval] with q ht ha he
  apply ContinuousLinearMap.ext
  intro v
  rw [π,plane_deriv ht ha,he]
  rfl

lemma projected {Q : ℝ → State} (hq : AnalyticAt ℝ Q 0) (hz : Q 0 = 0) :
    along tiny (Turn.projected D.π Q (X.vertex a)) =
      -along tiny (radial (D.D.Y.A ∘ Q)) := by
  have ht := hq.continuousAt.tendsto
  rw [hz] at ht
  rw [← along_neg,Scale.along_eq]
  apply Eventually.filter_mono (tiny_le.trans nhdsWithin_le_nhds)
  filter_upwards [ht.eventually D.derivative,Turn.chain D.analytic hq hz,
    D.D.proj_jacobian hq hz,ht.eventually D.straight,ht.eventually (D.D.axis.stationary D.D.Y.axis)]
    with s he hc hh hs ha
  change D.D.axial (X.vertex a) (Q s) = 1 at hs
  change D.D.transverse (X.vertex a) (Q s) = 0 at ha
  rw [Turn.projected,hc,he,hh,Channel.jacobian,ha,hs,mul_zero,mul_one,zero_sub]

end Box
end FastSector
end STLC3
