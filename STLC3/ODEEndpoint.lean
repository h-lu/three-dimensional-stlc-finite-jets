/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ODEPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace LocalODE
open Average
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {T : ℝ} {x : E} {q : C(UnitTime,E)}

variable (D : Solver F)

def restrict (q : C(UnitTime,E)) (s : UnitTime) : C(UnitTime,E) :=
  ⟨fun r => extPath q (s.val*r.val), (extPath_cont _).comp (continuous_const.mul continuous_subtype_val)⟩

omit [NormedSpace ℝ E] in
lemma restrict_norm (q : C(UnitTime,E)) (s : UnitTime) : ‖restrict q s‖ ≤ ‖q‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => q.norm_coe_le_norm _

omit [NormedSpace ℝ E] in
lemma restrict_finish (q : C(UnitTime,E)) (s : UnitTime) : restrict q s finish = q s := by
  change extPath q (s.val*1) = q s
  rw [mul_one,extPath,projIcc_of_mem _ s.property]

lemma Integral.restrict (h : Integral F T x q) (s : UnitTime) :
    Integral F (T*s.val) x (LocalODE.restrict q s) := by
  intro r
  have h₀ : s.val*r.val ∈ UnitTime :=
    ⟨mul_nonneg s.property.1 r.property.1,
      (mul_le_of_le_one_right s.property.1 r.property.2).trans s.property.2⟩
  have he : (∫ t in (0:ℝ)..r.val, F (extPath (LocalODE.restrict q s) t)) =
      ∫ t in (0:ℝ)..r.val, F (extPath q (s.val*t)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have hm : t ∈ UnitTime := uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) r.property ht
    change F (extPath (LocalODE.restrict q s) t) = _
    rw [extPath,projIcc_of_mem _ hm]
    rfl
  rw [he,mul_smul,intervalIntegral.smul_integral_comp_mul_left
    (f := fun t => F (extPath q t)),mul_zero]
  change extPath q (s.val*r.val) = _
  rw [extPath,projIcc_of_mem _ h₀]
  exact h ⟨_,h₀⟩

namespace Solver

def endAt (p : ℝ × E) := D.run p finish

lemma analytic : AnalyticAt ℝ D.endAt 0 :=
  ((ContinuousMap.evalCLM ℝ (M := E) finish).analyticAt _).comp D.regular

lemma zero : D.endAt 0 = 0 := by rw [endAt,D.start]; rfl

lemma starts : ∀ᶠ x in 𝓝 (0:E), D.endAt (0,x) = x := by
  have ht : Tendsto (fun x : E => ((0:ℝ),x)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually D.solves] with x hx
  simpa [endAt] using hx finish

lemma partial_time : ∀ᶠ p in 𝓝 (0 : ℝ × E), ∀ s : UnitTime,
    D.endAt (p.1*s.val,p.2) = D.run p s := by
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff_ball.mp D.unique
  have h := D.regular.continuousAt.tendsto
  rw [D.start] at h
  filter_upwards [D.solves,h.eventually (ball_mem_nhds (0:C(UnitTime,E)) hδ),
    continuousAt_fst.tendsto.eventually (ball_mem_nhds (0:ℝ) hδ)] with p hp hq ht s
  have h₁ : ‖p.1*s.val‖ < δ := by
    rw [norm_mul,Real.norm_eq_abs (s.val),abs_of_nonneg s.property.1]
    exact (mul_le_of_le_one_right (norm_nonneg _) s.property.2).trans_lt (by simpa using ht)
  have hh : (p.1*s.val,restrict (D.run p) s) ∈ ball (0:ℝ × C(UnitTime,E)) δ := by
    rw [mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt h₁ ((restrict_norm _ _).trans_lt (by simpa using hq))
  rw [endAt,hd _ hh _ (hp.restrict s),restrict_finish]

theorem equation : ∀ᶠ p in 𝓝 (0 : ℝ × E), D.endAt p = p.2 +
    ∫ t in (0:ℝ)..p.1, F (D.endAt (t,p.2)) := by
  filter_upwards [D.solves,D.partial_time] with p hp he
  have hei : (∫ t in (0:ℝ)..1, F (extPath (D.run p) t)) =
      ∫ t in (0:ℝ)..1, F (D.endAt (p.1*t,p.2)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    change F (extPath (D.run p) t) = F (D.endAt (p.1*t,p.2))
    rw [extPath,projIcc_of_mem _ ht]
    exact congrArg F (he ⟨t,ht⟩).symm
  have hh := hp finish
  change D.endAt p = p.2 + p.1 • (∫ t in (0:ℝ)..1, F (extPath (D.run p) t)) at hh
  rwa [hei,intervalIntegral.smul_integral_comp_mul_left (f := fun t => F (D.endAt (t,p.2))),
    mul_zero,mul_one] at hh

end Solver
end LocalODE
end STLC3
