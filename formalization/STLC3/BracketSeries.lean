/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RelatedFields
public import STLC3.AnalyticInverse
public import STLC3.GermNoetherian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
variable {κ : Type} {E V W : Field} {x y : State} {d k : ℕ} {s t : ℝ}


/-- ad_E^k V with the sign convention DW V - DV W for [V,W]. -/
def ad (E V : Field) (k : ℕ) : Field := (VectorField.lieBracket ℝ E)^[k] V

@[simp] lemma ad_zero (E V : Field) : ad E V 0 = V := rfl

lemma ad_succ (E V : Field) (k : ℕ) :
    ad E V (k+1) = VectorField.lieBracket ℝ E (ad E V k) :=
  Function.iterate_succ_apply' _ _ _

lemma ad_apply (E V : Field) (k : ℕ) (x : State) :
    ad E V (k+1) x = fderiv ℝ (ad E V k) x (E x) - fderiv ℝ E x (ad E V k x) := by
  rw [ad_succ]
  rfl

lemma ad_analytic (he : AnalyticAt ℝ E x) (hv : AnalyticAt ℝ V x) (k : ℕ) :
    AnalyticAt ℝ (ad E V k) x := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    rw [ad_succ]
    exact (analytic_eval ih.fderiv he).fun_sub (analytic_eval he.fderiv ih)

variable {F : State → State} {J Y : Field}

lemma ad_related (he : AnalyticAt ℝ E x) (hv : AnalyticAt ℝ V x)
    (hj : AnalyticAt ℝ J (F x)) (hy : AnalyticAt ℝ Y (F x))
    (hre : Relates F x E J) (hrv : Relates F x V Y) (k : ℕ) :
    Relates F x (ad E V k) (ad J Y k) := by
  induction k with
  | zero => exact hrv
  | succ k ih =>
    rw [ad_succ,ad_succ]
    refine ⟨hre.analytic,?_⟩
    have hf := hre.analytic.continuousAt.tendsto
    filter_upwards [he.eventually_analyticAt,(ad_analytic he hv k).eventually_analyticAt,
      hf.eventually hj.eventually_analyticAt,hf.eventually (ad_analytic hj hy k).eventually_analyticAt,
      hre.analytic.eventually_analyticAt,eventually_eventually_nhds.mpr hre.eq,
      eventually_eventually_nhds.mpr ih.eq] with y h₁ h₂ h₃ h₄ hF hE hV
    exact Relates.lie ⟨hF,hE⟩ ⟨hF,hV⟩ h₁.differentiableAt h₂.differentiableAt
      h₃.differentiableAt h₄.differentiableAt

lemma ad_scale (he : AnalyticAt ℝ E x) (hv : AnalyticAt ℝ V x) (k : ℕ) (s t : ℝ) :
    ad (s • E) (t • V) k =ᶠ[𝓝 x] (s^k*t) • ad E V k := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih.eventuallyEq_nhds,he.eventually_analyticAt,
      (ad_analytic he hv k).eventually_analyticAt] with y hy h₁ h₂
    rw [Pi.smul_apply,ad_apply,ad_apply,hy.fderiv_eq,hy.eq_of_nhds,
      fderiv_const_smul h₂.differentiableAt,fderiv_const_smul h₁.differentiableAt,
      smul_apply,smul_apply,Pi.smul_apply,
      Pi.smul_apply,map_smul,map_smul,smul_smul,smul_smul,smul_sub,pow_succ]
    rw [show s^k*t*s = s^k*s*t by ring,show s*(s^k*t) = s^k*s*t by ring]

end Transport
end STLC3
