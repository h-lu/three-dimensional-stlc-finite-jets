/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GaugeCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport
variable {W E : Field} {x : State}

lemma units_near (L : BasisMap) {P : State → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ y in 𝓝 (L x), P (L.symm y) :=
  L.symm.continuous.continuousAt.tendsto.eventually (by rw [L.symm_apply_apply]; exact h)

lemma jet_units (L : BasisMap) (d t : ℝ) (he : AnalyticAt ℝ E x) (hw : AnalyticAt ℝ W x)
    (k : ℕ) :
    jet (ad (units L d E) (units L t W) k) (L x) =
      jet (units L (d^k*t) (ad E W k)) (L x) := by
  have hh : ad (units L d E) (units L t W) k =ᶠ[𝓝 (L x)]
      units L (d^k*t) (ad E W k) := by
    filter_upwards [units_near L he.eventually_analyticAt,
      units_near L hw.eventually_analyticAt] with y ha hb
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using! ad_units L d t ha hb k
  rw [jet,jet,hh.eq_of_nhds,hh.fderiv_eq]

def slopeField (W : Field) (v : State) : Field := fun y => fderiv ℝ W y v

lemma slope_analytic (hw : AnalyticAt ℝ W x) (v : State) :
    AnalyticAt ℝ (slopeField W v) x := analytic_eval hw.fderiv analyticAt_const

lemma slope_hessian (hw : AnalyticAt ℝ W x) (u v : State) :
    fderiv ℝ (slopeField W v) x u = hessian W x u v := by
  let A := ContinuousLinearMap.apply ℝ State v
  change fderiv ℝ (A ∘ fderiv ℝ W) x u = _
  rw [fderiv_comp _ A.differentiableAt hw.fderiv.differentiableAt,A.hasFDerivAt.fderiv]
  rfl

lemma units_hessian (hw : AnalyticAt ℝ W x) (L : BasisMap) (d : ℝ) (u v : State) :
    hessian (units L d W) (L x) u v =
      d • L (hessian W x (L.symm u) (L.symm v)) := by
  have he : slopeField (units L d W) v =ᶠ[𝓝 (L x)]
      units L d (slopeField W (L.symm v)) := by
    filter_upwards [units_near L hw.eventually_analyticAt] with y hy
    have hd := units_D hy L d
    rw [L.apply_symm_apply] at hd
    rw [slopeField,hd]
    rfl
  rw [← slope_hessian (units_analytic L d hw),he.fderiv_eq,
    units_D (slope_analytic hw _) L d,← slope_hessian hw]
  rfl

end Transport

end STLC3
