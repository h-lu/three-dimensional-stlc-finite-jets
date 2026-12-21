/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BackSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Traverse
variable {x y z f g k u : ℝ → ℝ} {a b t d r s v w l D C M : ℝ}

lemma barrier (hc : ContinuousOn x (Icc 0 D)) (h₀ : 0 ≤ x 0)
    (hp : ∀ t ∈ Ico 0 D, x t = 0 → ∃ d : ℝ, 0 < d ∧ HasDerivAt x d t) :
    ∀ t ∈ Icc 0 D, 0 ≤ x t := by
  have hs : IsClosed ({t | 0 ≤ x t} ∩ Icc 0 D) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le continuousOn_const hc
  refine fun _ ht => hs.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h₀ ?_ ht
  intro t ht hh
  have hh' : 0 ≤ x t := hh (right_mem_Icc.mpr ht.1)
  rcases hh'.eq_or_lt with he|he
  · obtain ⟨d,hd,h⟩ := hp t ht he.symm
    exact (right_pos h hd).mono fun _ hl => (he.trans_lt hl).le
  have ht' : Icc 0 D ∈ 𝓝[>] t :=
    mem_of_superset (Ioo_mem_nhdsGT ht.2) (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ht.1))
  have hh₁ : Tendsto x (𝓝[>] t) (𝓝 (x t)) :=
    (hc t (Ico_subset_Icc_self ht)).tendsto.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr ht'))
  exact hh₁.eventually_const_le he

/-- Strict comparison up to an endpoint where only continuity is known. -/
lemma strict_terminal (hD : 0 < D) (hc : ContinuousOn x (Icc 0 D)) (h₀ : x 0 = 0)
    (hp : ∀ t ∈ Ico 0 D, ∃ d : ℝ, -C*|x t| < d ∧ HasDerivAt x d t) : 0 < x D := by
  have hx : ∀ t ∈ Icc 0 D, 0 ≤ x t := by
    apply barrier hc h₀.ge
    intro t ht he
    obtain ⟨d,hd,h⟩ := hp t ht
    rw [he,abs_zero,mul_zero] at hd
    exact ⟨d,hd,h⟩
  have hm : StrictMonoOn (fun t => Real.exp (C*t)*x t) (Icc 0 D) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hc) ?_
    rw [interior_Icc]
    intro t ht
    obtain ⟨d,hd,h⟩ := hp t (Ioo_subset_Ico_self ht)
    rw [abs_of_nonneg (hx _ (Ioo_subset_Icc_self ht))] at hd
    have he := ((hasDerivAt_id' t).const_mul C).exp.fun_mul h
    rw [he.deriv,mul_one,mul_assoc,← mul_add]
    exact mul_pos (Real.exp_pos _) (by linarith)
  have he := hm (left_mem_Icc.mpr hD.le) (right_mem_Icc.mpr hD.le) hD
  dsimp only at he
  rw [h₀,mul_zero] at he
  exact pos_of_mul_pos_right he (Real.exp_pos _).le


lemma backward_zero (hD : 0 < D) (ht : 0 < t) (h₀ : y 0 = t) (hd : 0 < d)
    (hl : t ≤ d*D)
    (hh : ∀ s ∈ Icc 0 D, ∃ r : ℝ, d ≤ r ∧ HasDerivAt y (-r) s) :
    ∃ u ∈ Ioc 0 D, y u = 0 ∧ (∀ s ∈ Icc 0 u, y s ∈ Icc 0 t) ∧
      ∀ s ∈ Ico 0 u, 0 < y s := by
  have h (s) (hs : s ∈ Icc 0 D) : DifferentiableAt ℝ y s ∧ deriv y s ≤ -d := by
    obtain ⟨r,hr,he⟩ := hh s hs
    exact ⟨he.differentiableAt,he.deriv.trans_le (neg_le_neg hr)⟩
  have hc : ContinuousOn y (Icc 0 D) := fun _ hs => (h _ hs).1.continuousAt.continuousWithinAt
  have hm : StrictAntiOn y (Icc 0 D) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hc ?_
    rw [interior_Icc]
    exact fun _ hs => (h _ (Ioo_subset_Icc_self hs)).2.trans_lt (neg_lt_zero.mpr hd)
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope y hD hc
    (fun _ h₁ => (h _ (Ioo_subset_Icc_self h₁)).1.differentiableWithinAt)
  have hy := (h _ (Ioo_subset_Icc_self hs)).2
  rw [he,h₀,sub_zero,div_le_iff₀ hD] at hy
  obtain ⟨u,hu,hz⟩ := intermediate_value_Icc' hD.le hc
    (show (0:ℝ) ∈ Icc (y D) (y 0) from ⟨by linarith,ht.le.trans_eq h₀.symm⟩)
  have hu' : Icc 0 u ⊆ Icc 0 D := Icc_subset_Icc_right hu.2
  refine ⟨u,⟨hu.1.lt_of_ne (fun he => ht.ne (hz.symm.trans ((congrArg y he.symm).trans h₀))),
      hu.2⟩,hz,?_,?_⟩
  · intro s hs
    exact ⟨hz.ge.trans (hm.antitoneOn (hu' hs) hu hs.2),
      (hm.antitoneOn (left_mem_Icc.mpr hD.le) (hu' hs) hs.1).trans_eq h₀⟩
  intro s hs
  exact hz.ge.trans_lt (hm (hu' (Ico_subset_Icc_self hs)) hu hs.2)

lemma early_meet (ht : 0 < t) (hx : ContinuousOn x (Icc 0 t)) (hy : ContinuousOn y (Icc 0 t))
    (h₀ : x 0 < y 0) :
    ∃ u ∈ Ioc 0 t, (u = t ∨ x u = y u) ∧ ∀ s ∈ Icc 0 u, x s ≤ y s := by
  obtain ⟨u,hu,he,h⟩ := System.Cut.first_level (rev := false) (c := 0)
    (hy.sub hx) ht.le (sub_nonneg.mpr h₀.le)
  change u = t ∨ y u - x u = 0 at he
  have hp : 0 < u := by
    refine hu.1.lt_of_ne ?_
    rintro rfl
    exact he.elim ht.ne (fun h' => h₀.ne' (sub_eq_zero.mp h'))
  exact ⟨u,⟨hp,hu.2⟩,he.imp_right (fun h' => (sub_eq_zero.mp h').symm),
    fun s hs => sub_nonneg.mp (h s (Icc_subset_Icc_right hu.2 hs) hs.2)⟩

end Traverse
end STLC3
