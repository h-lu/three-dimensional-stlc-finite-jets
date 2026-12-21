/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VisitLift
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

lemma height_nonneg :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ w.height s := by
  obtain ⟨_,_,hh⟩ := w.B₀_bounds
  apply nonneg_of_radial w.height_analytic w.height_zero
  filter_upwards [w.height_radial.filter_mono nhdsWithin_le_nhds,hh,
    w.pz_limit.eventually_const_lt one_pos] with s he hb hp
  rw [he]
  exact div_nonneg hb.1 hp.le

lemma gamma_nonneg : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ w.gamma s := by
  filter_upwards [w.tolls_positive,w.chosen] with s hp ht
  unfold gamma charge
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j).le (ht.1 j)

/-- A positive price derivative supplies a strict margin in the upper
bound for the lifted height, even for identically zero spent times. -/
theorem margin :
    ∃ r : ℝ, 1 < r ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), r * w.height s ≤ w.gamma s := by
  obtain ⟨C,hC,hb⟩ := w.B₀_bounds
  have hc : 0 < C := by linarith
  obtain ⟨r,hr,ht⟩ := exists_between (show (1:ℝ) < 1 + 1/(2*C) by
    exact lt_add_of_pos_right _ (by positivity))
  have hp := (tendsto_const_nhds (x := r)).div w.pz_limit one_ne_zero
  rw [div_one] at hp
  refine ⟨r,hr,?_⟩
  have hh : AnalyticAt ℝ (fun s => w.gamma s - r * w.height s) 0 :=
    w.gamma_analytic.fun_sub (analyticAt_const.fun_mul w.height_analytic)
  suffices he : ∀ᶠ s in 𝓝[>] (0:ℝ),
      0 ≤ radial (fun t => w.gamma t - r * w.height t) s from
    (nonneg_of_radial hh (by simp [w.height_zero,w.gamma_zero]) he).mono fun _ h =>
      sub_nonneg.mp h
  filter_upwards [hb,hp.eventually_le_const ht,w.gamma_deriv,
    w.height_radial.filter_mono nhdsWithin_le_nhds,
    w.gamma_analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    w.height_analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds]
    with s hs hv hd he hg ha
  simp only [Pi.div_apply] at hv
  have hl := mul_le_mul_of_nonneg_right hv hs.1
  have hu : 1/(2*C) * w.B₀ s ≤ w.gamma s / 2 := by
    have h := hs.2.2
    field_simp
    linarith
  have h₁ : r * radial w.height s ≤ radial w.gamma s := by
    rw [he,← mul_div_assoc,← div_mul_eq_mul_div]
    linarith
  have h₂ := hg.differentiableAt.hasDerivAt.sub (ha.differentiableAt.hasDerivAt.const_mul r)
  change HasDerivAt (fun t => w.gamma t - r * w.height t) _ s at h₂
  simp only [radial,h₂.deriv,smul_eq_mul] at h₁ ⊢
  linarith

lemma height_le : ∀ᶠ s in 𝓝[>] (0:ℝ), w.height s ≤ w.gamma s := by
  obtain ⟨_,hr,hh⟩ := w.margin
  filter_upwards [w.height_nonneg,hh] with s hs he
  exact (le_mul_of_one_le_left hs hr.le).trans he

lemma gamma_small (h : f.Realizes P Q b c) :
    Tendsto (fun s => w.gamma s / f.price (w.base s)) (𝓝[>] 0) (𝓝 0) := by
  have ht := f.tolerance_limit.comp w.right
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [w.gamma_nonneg,w.right.eventually h.small] with s hg hs
    exact div_nonneg hg hs.1.le
  filter_upwards [w.gamma_bounds h,w.right.eventually h.small] with s hg hs
  rw [div_le_iff₀ hs.1,mul_comm]
  exact hg.2.le

lemma height_small (h : f.Realizes P Q b c) :
    Tendsto (fun s => w.height s / f.price (w.base s)) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (w.gamma_small h)
  · filter_upwards [w.height_nonneg,w.right.eventually h.small] with s hh hs
    exact div_nonneg hh hs.1.le
  filter_upwards [w.height_le,w.right.eventually h.small] with s hh hs
  exact div_le_div_of_nonneg_right hh hs.1.le

lemma radial_small (h : f.Realizes P Q b c) :
    Tendsto (fun s => radial w.height s / f.price (w.base s)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := w.B₀_bounds
  have ht := ((w.gamma_small h).const_mul C).div w.pz_limit one_ne_zero
  rw [mul_zero,zero_div] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [w.height_radial.filter_mono nhdsWithin_le_nhds,hb,
      w.right.eventually h.small,w.pz_limit.eventually_const_lt one_pos] with s he hs hh hp
    rw [he]
    exact div_nonneg (div_nonneg hs.1 hp.le) hh.1.le
  filter_upwards [w.height_radial.filter_mono nhdsWithin_le_nhds,hb,
    w.right.eventually h.small,w.pz_limit.eventually_const_lt one_pos] with s he hs hh hp
  simp only [Pi.div_apply]
  rw [he,div_right_comm,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hs.2.2 hh.1.le) hp.le

end Visit
end Hierarchy.Family
end STLC3
