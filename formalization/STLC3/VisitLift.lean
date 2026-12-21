/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RadialCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K)

variable {f}
namespace Visit
variable (w : f.Visit)

def slope (s : ℝ) : ℝ := charge (w.tolls s) (deriv w.pre s) / w.pz s
def height := Average.primitive w.slope
def raised (s : ℝ) := w.q s + w.height s • F.point 0 1

lemma slope_analytic : AnalyticAt ℝ w.slope 0 :=
  (charge_analytic w.tolls_analytic w.regular.deriv).fun_div w.pz_analytic
    (by rw [w.pz_zero]; exact one_ne_zero)

lemma height_analytic : AnalyticAt ℝ w.height 0 := Average.primitive_analytic w.slope_analytic
lemma height_zero : w.height 0 = 0 := Average.primitive_zero _

lemma raised_analytic : AnalyticAt ℝ w.raised 0 :=
  w.q_analytic.fun_add (w.height_analytic.fun_smul analyticAt_const)
lemma raised_zero : w.raised 0 = 0 := by simp only [raised,w.q_zero,w.height_zero,zero_smul,zero_add]
@[simp] lemma raised_P (s : ℝ) : F.P (w.raised s) = F.P (w.q s) := by simp [raised]
@[simp] lemma raised_Z (s : ℝ) : F.Z (w.raised s) = F.Z (w.q s) + w.height s := by simp [raised]

lemma height_radial : ∀ᶠ s in 𝓝 (0:ℝ), radial w.height s = w.B₀ s / w.pz s := by
  filter_upwards [Average.primitive_deriv w.slope_analytic] with s hs
  rw [height,radial,hs.deriv,slope,B₀,radial,charge_scale,smul_eq_mul,mul_div_assoc]

lemma raised_radial :
    ∀ᶠ s in 𝓝 (0:ℝ), radial w.raised s =
      radial w.q s + radial w.height s • F.point 0 1 := by
  filter_upwards [w.q_analytic.eventually_analyticAt,w.height_analytic.eventually_analyticAt]
    with s hs ht
  have hd := hs.differentiableAt.hasDerivAt.add
    (ht.differentiableAt.hasDerivAt.smul_const (F.point 0 1))
  change HasDerivAt w.raised _ s at hd
  rw [radial,hd.deriv,smul_add,smul_smul]
  rfl

theorem tangent (hr : f.Realizes P Q b c) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), w.p s (radial w.raised s) = 0 := by
  filter_upwards [w.pairing hr,w.pz_limit.eventually_const_lt one_pos,
    (w.height_radial.and w.raised_radial).filter_mono nhdsWithin_le_nhds] with s he hp hs
  rw [hs.2,map_add,map_smul,he,hs.1,smul_eq_mul,← pz,div_mul_cancel₀ _ hp.ne',neg_add_cancel]

lemma gamma_analytic : AnalyticAt ℝ w.gamma 0 := charge_analytic w.tolls_analytic w.regular
lemma gamma_zero : w.gamma 0 = 0 := by simp [gamma,w.init,charge]

lemma B₀_bounds :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      0 ≤ w.B₀ s ∧ w.gamma s ≤ 2 * w.B₀ s ∧ w.B₀ s ≤ C * w.gamma s := by
  obtain ⟨C,hC,hh⟩ := w.speed_bound
  refine ⟨C,hC,?_⟩
  filter_upwards [w.tolls_positive,hh] with s hp ht
  simp only [B₀,gamma,charge,Finset.mul_sum]
  refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hp j).le (ht j).2.2.1,
    Finset.sum_le_sum fun j _ => ?_,Finset.sum_le_sum fun j _ => ?_⟩
  · rw [mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (ht j).2.1 (hp j).le
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (ht j).2.2.2 (hp j).le

lemma gamma_deriv :
    ∀ᶠ s in 𝓝[>] (0:ℝ), w.B₀ s + w.gamma s / 2 ≤ radial w.gamma s := by
  obtain ⟨_,_,ht⟩ := radial_bounds_all w.tolls_analytic w.tolls_zero
    (fun j => Or.inr (w.tolls_positive.mono fun _ h => h j))
  filter_upwards [ht,w.chosen,(charge_radial w.tolls_analytic w.regular).filter_mono
    nhdsWithin_le_nhds] with s hs hu hd
  unfold gamma B₀
  rw [hd,add_comm _ (charge (w.tolls s) (radial w.pre s))]
  apply add_le_add_right
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  simp only [charge,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  linarith only [mul_le_mul_of_nonneg_right (hs j).2.1 (hu.1 j)]

end Visit
end Hierarchy.Family
end STLC3
