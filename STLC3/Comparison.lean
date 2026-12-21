/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Estimates
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A fixed null set can contain the projection of the *whole* trajectory.
Translate in the plane, with the same displacement for all times. -/
lemma ae_translate {P : Plane → Prop} (h : ∀ᵐ x ∂volume, P x)
    {f : ℝ → Plane} {T : ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    ∀ᵐ v ∂volume, ∀ᵐ t ∂volume.restrict (Icc 0 T), P (f t + v) := by
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hgood : ∀ᵐ x ∂volume, x ∉ N := by simpa [ae_iff]
  have hm := hf.aemeasurable (μ := volume) measurableSet_Icc
  let g := hm.mk f
  have hgm : Measurable g := hm.measurable_mk
  have H : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ v ∂volume, g t + v ∉ N :=
    Eventually.of_forall (fun t => (measurePreserving_add_left volume (g t)).quasiMeasurePreserving.ae
      hgood)
  have H' : ∀ᵐ v ∂volume, ∀ᵐ t ∂volume.restrict (Icc 0 T), g t + v ∉ N :=
    (Measure.ae_ae_comm (p := fun t v => g t + v ∉ N)
      (hN.preimage ((hgm.comp measurable_fst).add measurable_snd)).compl).mp H
  filter_upwards [H'] with v hv
  filter_upwards [hv, hm.ae_eq_mk] with t ht ht'
  rw [ht']
  exact not_not.mp (fun hn => ht (hsub hn))

lemma exists_translate {P : Plane → Prop} (h : ∀ᵐ x ∂volume, P x)
    {f : ℝ → Plane} {T : ℝ} (hf : ContinuousOn f (Icc 0 T)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : Plane, ‖v‖ < δ ∧ ∀ᵐ t ∂volume.restrict (Icc 0 T), P (f t + v) := by
  have hh := ae_translate h hf
  by_contra hfail
  have hpos := isOpen_ball.measure_pos (volume : Measure Plane)
    (show (ball (0 : Plane) δ).Nonempty from ⟨0, mem_ball_self hδ⟩)
  apply hpos.ne'
  apply measure_mono_null _ (ae_iff.mp hh)
  intro x hx
  simp only [mem_ball, dist_zero_right] at hx
  exact fun hg => hfail ⟨x, hx, hg⟩

section Scalar

variable {y : ℝ → ℝ} {T M K A B : ℝ}

/-- Integrate a one-sided derivative inequality on a subinterval. -/
lemma ac_lower (hy : AbsolutelyContinuousOnInterval y 0 T)
    (hd : ∀ᵐ r ∂volume.restrict (Icc 0 T), -M ≤ deriv y r)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    -M * (t-s) ≤ y t - y s := by
  have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs ht
  have hst' := hy.mono (show uIcc s t ⊆ uIcc 0 T by
    rw [uIcc_of_le hst]; exact hsub.trans Icc_subset_uIcc)
  have hi := intervalIntegral.integral_mono_ae_restrict hst
    (intervalIntegrable_const (c := -M)) hst'.intervalIntegrable_deriv
    (ae_mono (Measure.restrict_mono hsub le_rfl) hd)
  rwa [hst'.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hi

/-- Use the initial lower bound for the lower comparison, and the terminal upper
bound for the upper comparison. The scalar inequality can have a term in |y|. -/
theorem ac_two_ends (hy : AbsolutelyContinuousOnInterval y 0 T)
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hB : 0 ≤ B) (hKT : K*T ≤ 1/2)
    (h₀ : -A ≤ y 0) (h₁ : y T ≤ A)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 T), -(K * |y t| + B) ≤ deriv y t) :
    ∀ t ∈ Icc 0 T, |y t| ≤ 2 * (A + B*T) := by
  have hc := hy.continuousOn
  rw [uIcc_of_le hT] at hc
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hc.abs
  have hM : 0 ≤ K * |y s| + B := by positivity
  have hd' : ∀ᵐ t ∂volume.restrict (Icc 0 T), -(K * |y s| + B) ≤ deriv y t := by
    filter_upwards [hd, ae_restrict_mem measurableSet_Icc] with t ht ht'
    exact le_trans (neg_le_neg (add_le_add (mul_le_mul_of_nonneg_left (hmax ht') hK) le_rfl)) ht
  have habs : |y s| ≤ A + (K*|y s|+B)*T := by
    rw [abs_le]
    constructor
    · linarith [ac_lower hy hd' le_rfl hs.1 hs.2, mul_le_mul_of_nonneg_left hs.2 hM]
    · linarith [ac_lower hy hd' hs.1 hs.2 le_rfl, mul_nonneg hM hs.1]
  intro t ht
  exact (show |y t| ≤ |y s| from hmax ht).trans
    (by linarith [mul_le_mul_of_nonneg_right hKT (abs_nonneg (y s))])

end Scalar
end STLC3
