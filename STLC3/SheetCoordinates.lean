/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TransportCoordinates
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open SecondOrder

namespace Sheet
variable {A : Sheet} {V E W : Field} {z : Domain} {w s r : ℝ} {e : State}
    {π ψ : Domain → Axis}

variable {χ ψ : Field} {c d : ℝ}


/-- Frozen chart, time unit d, row multiplier c. -/
def convertSheet (A : Sheet) (χ ψ : Field) (d c : ℝ) : Sheet where
  q y := χ (A.q y)
  p y := c • (A.p y).comp (fderiv ℝ ψ (χ (A.q y)))
  τ t := A.τ t/d

lemma state_deriv (hc : Coordinates χ ψ (A.q z)) (ha : AnalyticAt ℝ A.q z)
    (u : Domain) :
    fderiv ℝ (A.convertSheet χ ψ d c).q z u =
      fderiv ℝ χ (A.q z) (fderiv ℝ A.q z u) := by
  exact DFunLike.congr_fun (hc.toChart.differentiableAt.hasFDerivAt.comp z
    ha.differentiableAt.hasFDerivAt).fderiv u

lemma dual_analytic (hc : Coordinates χ ψ (A.q z)) (ha : AnalyticAt ℝ A.q z)
    (hp : AnalyticAt ℝ A.p z) : AnalyticAt ℝ (A.convertSheet χ ψ d c).p z := by
  have hh := hc.fromChart.fderiv.comp_of_eq (hc.toChart.comp ha) rfl
  exact analyticAt_const.fun_smul
    (((ContinuousLinearMap.compL ℝ State State ℝ).analyticAt_bilinear _).comp (hp.prod hh))

lemma dual_deriv (hc : Coordinates χ ψ (A.q z)) (ha : AnalyticAt ℝ A.q z)
    (hp : AnalyticAt ℝ A.p z) (u : Domain) (v : State) :
    fderiv ℝ (A.convertSheet χ ψ d c).p z u v =
      c * (A.p z (hessian ψ (χ (A.q z)) (fderiv ℝ (A.convertSheet χ ψ d c).q z u) v) +
        fderiv ℝ A.p z u (fderiv ℝ ψ (χ (A.q z)) v)) := by
  have hh := hc.fromChart.fderiv.differentiableAt.hasFDerivAt.comp z
    (hc.toChart.comp ha).differentiableAt.hasFDerivAt
  have hd := (hp.differentiableAt.hasFDerivAt.clm_comp hh).const_smul c
  refine (congrArg (fun L : Domain →L[ℝ] Axis => L u v) hd.fderiv).trans ?_
  rfl

lemma pair_tangent (hc : Coordinates χ ψ (A.q z)) (ha : AnalyticAt ℝ A.q z)
    (w : ℝ) :
    (A.convertSheet χ ψ d c).pairing w z = c*A.pairing w z := by
  rw [pairing,delta,state_deriv hc ha]
  change c*A.p z (fderiv ℝ ψ (χ (A.q z)) (fderiv ℝ χ (A.q z) _)) = _
  rw [hc.cancel]
  rfl

lemma scaled_payment (hc : Coordinates χ ψ (A.q z))
    (hr : Relates χ (A.q z) (d • V) W) :
    (A.convertSheet χ ψ d c).payment W z = c*(d*A.payment V z) := by
  change c*((A.p z).comp (fderiv ℝ ψ (χ (A.q z)))) (W (χ (A.q z))) = _
  rw [hc.pair hr,Pi.smul_apply,map_smul,smul_eq_mul]
  rfl

namespace Solves
variable (h : A.Solves V z)
include h

lemma convert_state (hc : Coordinates χ ψ (A.q z)) (hd : d ≠ 0)
    (hr : Relates χ (A.q z) (d • V) W) :
    fderiv ℝ (A.convertSheet χ ψ d c).q z (0,1) =
      (A.τ z.1/d) • W (χ (A.q z)) := by
  rw [state_deriv hc h.state,h.ode.self_of_nhds,velocity,map_smul,← hr.atPoint,
    Pi.smul_apply,map_smul,smul_smul,div_mul_cancel₀ _ hd]

lemma convert_dual (hc : Coordinates χ ψ (A.q z)) (hd : d ≠ 0)
    (hr : Relates χ (A.q z) (d • V) W) (hw : AnalyticAt ℝ W (χ (A.q z))) :
    fderiv ℝ (A.convertSheet χ ψ d c).p z (0,1) =
      (A.τ z.1/d) • (A.convertSheet χ ψ d c).adjoint W z := by
  apply ContinuousLinearMap.ext
  intro v
  have hv := variation_eq (hc.back hr) hw (by rw [hc.inverse]; exact h.field) v
  rw [hc.inverse] at hv
  have he := congrArg (A.p z) hv
  rw [map_add,map_smul,smul_eq_mul] at he
  rw [dual_deriv hc h.state h.dual,h.convert_state hc hd hr,h.adj.self_of_nhds,
    map_smul,smul_apply,map_smul,smul_eq_mul,smul_apply]
  simp only [adjoint,convertSheet,neg_apply,ContinuousLinearMap.comp_apply,smul_apply,smul_eq_mul]
  field_simp
  linear_combination c * A.τ z.1 * he


theorem convert_solves (hc : Coordinates χ ψ (A.q z)) (hd : d ≠ 0)
    (hr : Relates χ (A.q z) (d • V) W) (hw : AnalyticAt ℝ W (χ (A.q z))) :
    (A.convertSheet χ ψ d c).Solves W z := by
  have ht := h.state.continuousAt.tendsto
  have hs := hc.toChart.continuousAt.tendsto.comp ht
  have he : ∀ᶠ y in 𝓝 z, A.Solves V y ∧ Coordinates χ ψ (A.q y) ∧
      Relates χ (A.q y) (d • V) W ∧ AnalyticAt ℝ W (χ (A.q y)) := by
    filter_upwards [h.near,ht.eventually hc.near,ht.eventually hr.eq.eventually_nhds,
      hs.eventually hw.eventually_analyticAt] with y hy hf hg hk
    exact ⟨hy,hf,⟨hf.toChart,hg⟩,hk⟩
  refine ⟨hw,hc.toChart.comp h.state,dual_analytic hc h.state h.dual,
    h.time.fun_div analyticAt_const hd,div_ne_zero h.duration hd,?_,?_⟩
  · exact he.mono fun _ hy => hy.1.convert_state hy.2.1 hd hy.2.2.1
  exact he.mono fun _ hy => hy.1.convert_dual hy.2.1 hd hy.2.2.1 hy.2.2.2

end Solves
end Sheet
end Transport
end STLC3
