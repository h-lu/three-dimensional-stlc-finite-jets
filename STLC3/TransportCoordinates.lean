/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SegmentPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
variable {E V W χ ψ : Field} {d c t : ℝ} {x : State} {p : Axis}


/-- A two-sided analytic coordinate change at one point. -/
structure Coordinates (χ ψ : Field) (x : State) : Prop where
  toChart : AnalyticAt ℝ χ x
  fromChart : AnalyticAt ℝ ψ (χ x)
  left : ∀ᶠ y in 𝓝 x, ψ (χ y) = y
  right : ∀ᶠ y in 𝓝 (χ x), χ (ψ y) = y

namespace Coordinates
variable (h : Coordinates χ ψ x)
include h

lemma inverse : ψ (χ x) = x := h.left.self_of_nhds

lemma near : ∀ᶠ y in 𝓝 x, Coordinates χ ψ y := by
  have ht := h.toChart.continuousAt.tendsto
  filter_upwards [h.toChart.eventually_analyticAt,ht.eventually h.fromChart.eventually_analyticAt,
    h.left.eventually_nhds,ht.eventually h.right.eventually_nhds] with y ha hb hc hd
  exact ⟨ha,hb,hc,hd⟩

lemma cancel (v : State) : fderiv ℝ ψ (χ x) (fderiv ℝ χ x v) = v := by
  have he := h.fromChart.differentiableAt.hasFDerivAt.comp x
    h.toChart.differentiableAt.hasFDerivAt
  exact DFunLike.congr_fun (he.unique ((hasFDerivAt_id _).congr_of_eventuallyEq h.left)) v

lemma back (hr : Relates χ x V W) : Relates ψ (χ x) W V := by
  have ht := h.fromChart.continuousAt.tendsto
  rw [h.inverse] at ht
  refine ⟨h.fromChart,?_⟩
  filter_upwards [h.right,ht.eventually h.near,ht.eventually hr.eq] with y hy hn he
  have ha := hn.cancel (V (ψ y))
  rw [he,hy] at ha
  exact ha

lemma pair (hr : Relates χ x V W) (p : Axis) :
    (p.comp (fderiv ℝ ψ (χ x))) (W (χ x)) = p (V x) := by
  rw [ContinuousLinearMap.comp_apply,← hr.atPoint,h.cancel]

lemma jet_pair (he : AnalyticAt ℝ E x) (hv : AnalyticAt ℝ V x)
    {J : Field} (hj : AnalyticAt ℝ J (χ x)) (hw : AnalyticAt ℝ W (χ x))
    (hre : Relates χ x (d • E) J) (hrv : Relates χ x (t • V) W)
    (p : Axis) (k : ℕ) :
    (p.comp (fderiv ℝ ψ (χ x))) (ad J W k (χ x)) = d^k*t*p (ad E V k x) := by
  rw [scaled_ad he hv hj hw hre hrv,ContinuousLinearMap.comp_apply,h.cancel,
    map_smul,smul_eq_mul]

end Coordinates

/-- Differentiated pushforward, with order of Hessian arguments
chosen for the transformed adjoint equation. -/
lemma variation_eq (hr : Relates ψ x W (d • V)) (hw : AnalyticAt ℝ W x)
    (hv : AnalyticAt ℝ V (ψ x)) (v : State) :
    hessian ψ x (W x) v + fderiv ℝ ψ x (fderiv ℝ W x v) =
      d • fderiv ℝ V (ψ x) (fderiv ℝ ψ x v) := by
  have he := hr.analytic.fderiv.differentiableAt.hasFDerivAt.clm_apply
    hw.differentiableAt.hasFDerivAt
  have hd := ((hv.differentiableAt.hasFDerivAt.comp x
    hr.analytic.differentiableAt.hasFDerivAt).const_smul d)
  have hh := DFunLike.congr_fun (he.unique (hd.congr_of_eventuallyEq hr.eq)) v
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply] at hh
  rw [hessian,((hr.analytic.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)).eq,add_comm]
  exact hh

end Transport
end STLC3
