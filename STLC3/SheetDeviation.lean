/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SkewCurve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame.Preparation Tame.OnStrip SecondOrder

namespace Sheet
variable {A : Sheet} {L : Axis} {V W : Field} {z : Domain} {s v : ℝ}
    {M r : Value tiny}

def tangentAt (A : Sheet) (z : Domain) : State := delta A.q z.1 z

def deviation (A : Sheet) (L : Axis) (W : Field) (z : Domain) :=
  skew L (A.tangentAt z) (W (A.q z))

lemma tangent_analytic (h : AnalyticAt ℝ A.q z) : AnalyticAt ℝ A.tangentAt z :=
  analytic_eval h.fderiv ((analytic_fst _).prod analyticAt_const)

lemma deviation_analytic (L : Axis) (ha : AnalyticAt ℝ A.q z)
    (hw : AnalyticAt ℝ W (A.q z)) : AnalyticAt ℝ (A.deviation L W) z :=
  Skew.analytic L (tangent_analytic ha) (hw.comp ha)

lemma tangent_radial {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Domain → G} (h : AnalyticAt ℝ f z) :
    delta f z.1 z = radial (fun s => f (s,z.2)) z.1 := by
  have hc : HasDerivAt (fun s => f (s,z.2)) (fderiv ℝ f z (1,0)) z.1 :=
    h.differentiableAt.hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  rw [radial,hc.deriv,← map_smul,delta]
  simp

lemma Solves.deviation_rate (h : A.Solves V z) (L : Axis) (hw : AnalyticAt ℝ W (A.q z)) :
    fractionDr (A.deviation L W) z =
      A.τ z.1 • (skew L (fderiv ℝ V (A.q z) (A.tangentAt z) +
        logRate A.τ z z.1 • V (A.q z)) (W (A.q z)) +
        skew L (A.tangentAt z) (fderiv ℝ W (A.q z) (V (A.q z)))) := by
  have hg : HasDerivAt (fun t => W (A.q (axisTime z A.τ t)))
      (fderiv ℝ W (A.q z) (V (A.q z))) 0 :=
    hw.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h.q_rate (by simp)
  have hd := Skew.derivative L (h.tangent z.1) hg
  simp only [time_zero] at hd
  have he := to_fraction (q := fun y => skew L (delta A.q z.1 y) (W (A.q y))) h.duration hd
  exact (fraction_deriv (deviation_analytic L h.state hw)).unique he

lemma Solves.other_rate (h : A.Solves V z) (hw : AnalyticAt ℝ W (A.q z)) :
    fractionDr (A.payment W) z =
      A.τ z.1 * A.p z (VectorField.lieBracket ℝ V W (A.q z)) := by
  have hp : AnalyticAt ℝ (A.payment W) z := analytic_eval h.dual (hw.comp h.state)
  exact (fraction_deriv hp).unique (to_fraction (q := A.payment W) h.duration (h.pairing hw))

end Sheet
end Transport
end STLC3
