/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MotionRecover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion

variable {ι : Type*} [Fintype ι] {m : ℕ} {v : ι → Input m}
    {a b : Coeff ι} {X : System m} {l A : ℝ} {x y : State}

def slice (p r : UnitTime) : C(UnitTime,UnitTime) where
  toFun s := ⟨p.val + (r.val-p.val)*s.val, by
    have h₁ := p.property
    have h₂ := r.property
    have h₃ := s.property
    constructor
    · nlinarith [mul_nonneg h₁.1 (sub_nonneg.mpr h₃.2),mul_nonneg h₂.1 h₃.1]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁.2) (sub_nonneg.mpr h₃.2),
      mul_nonneg (sub_nonneg.mpr h₂.2) h₃.1]⟩
  continuous_toFun := by fun_prop

@[simp] lemma slice_finish (p r : UnitTime) : slice p r finish = r := by
  ext
  simp [slice,finish]

def cut (a : Coeff ι) (p r : UnitTime) : Coeff ι :=
  fun i => (r.val - p.val) • (a i).comp (slice p r)

lemma comp_le {H : Type*} [NormedAddCommGroup H] (q : C(UnitTime,H)) (p r : UnitTime) :
    ‖q.comp (slice p r)‖ ≤ ‖q‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => q.norm_coe_le_norm _

lemma cut_le (a : Coeff ι) (p r : UnitTime) : ‖cut a p r‖ ≤ ‖a‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [cut,norm_smul,Real.norm_eq_abs]
  have he : |r.val - p.val| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [p.property.1,p.property.2,r.property.1,r.property.2]
  exact (mul_le_of_le_one_left (norm_nonneg _) he).trans
    ((comp_le _ _ _).trans (norm_le_pi_norm _ _))

lemma cut_rhs (a : Coeff ι) (p r : UnitTime) (q : PathSpace) (X : System m) (v : ι → Input m)
    {t : ℝ} (ht : t ∈ UnitTime) :
    rhs v X (cut a p r) (q.comp (slice p r)) t =
      (r.val-p.val) • rhs v X a q (p.val+(r.val-p.val)*t) := by
  have h₁ : p.val+(r.val-p.val)*t ∈ UnitTime := (slice p r ⟨t,ht⟩).property
  simp only [rhs,atTime,cut,Average.extPath,projIcc_of_mem _ ht,projIcc_of_mem _ h₁,
    ContinuousMap.smul_apply,ContinuousMap.comp_apply,Finset.smul_sum,smul_eq_mul,mul_smul]
  rfl

lemma Equation.cut_eq {q : PathSpace} (h : Equation v X a x q) (hq : ‖q‖ ≤ X.region.r)
    (p r : UnitTime) : Equation v X (cut a p r) (q p) (q.comp (slice p r)) := by
  intro s
  let f := rhs v X a q
  have hc : Continuous f := continuous_rhs v a hq
  have h₁ : (∫ t in (0:ℝ)..s.val, rhs v X (cut a p r) (q.comp (slice p r)) t) =
      (∫ t in p.val..(slice p r s).val, f t) := by
    calc
      _ = ∫ t in (0:ℝ)..s.val, (r.val-p.val) • f (p.val+(r.val-p.val)*t) :=
        intervalIntegral.integral_congr fun t ht => cut_rhs a p r q X v
          (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) s.property ht)
      _ = _ := by
        rw [intervalIntegral.integral_smul,intervalIntegral.smul_integral_comp_add_mul,mul_zero,add_zero]
        rfl
  rw [ContinuousMap.comp_apply,h₁,h p,h (slice p r s),add_assoc]
  rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]

theorem cut_path (hv : ∀ i, InCube (v i)) (X : System m) :
    ∀ᶠ z in 𝓝 (0 : Coeff ι × State), ∀ p r,
      path hv X (cut z.1 p r,path hv X z p) = (path hv X z).comp (slice p r) := by
  obtain ⟨d,hd,h⟩ := recover hv X
  filter_upwards [integral hv X,small_norm (path_analytic hv X).continuousAt (path_zero hv X)
    (lt_min hd X.region.rpos),small_norm (f := (Prod.fst : Coeff ι × State → _))
      continuousAt_fst rfl hd] with z he hp ha p r
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hp
  exact h ((cut_le _ _ _).trans_lt ha) ((comp_le _ _ _).trans_lt h₁)
    (Equation.cut_eq he h₂.le p r)

end Motion
end STLC3
