/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProjectedVelocity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

lemma small_derivative {C : ℝ} (hc : 0 ≤ C) (hf : f 0 = 0)
    (ht : Tendsto f (𝓝[>] 0) (𝓝 0))
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), HasDerivAt f (g s) s ∧ |g s| ≤ C*|f s| + s^k) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), |f s| ≤ s^k := by
  have h₀ : ContinuousWithinAt f (Ioi 0) 0 := by rw [ContinuousWithinAt,hf]; exact ht
  obtain ⟨δ,hδ,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  have hi : Tendsto (fun s : ℝ => (C+1)*s) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0)
      from nhdsWithin_le_nhds).const_mul (C+1)
  filter_upwards [Ioo_mem_nhdsGT hδ,hi.eventually_le_const one_pos] with s hs hi
  have hh : ContinuousOn f (Icc 0 s) := by
    intro u hu
    rcases hu.1.eq_or_lt with he|he
    · rw [← he]
      exact (continuousWithinAt_Ioi_iff_Ici.mp h₀).mono Icc_subset_Ici_self
    exact (h ⟨he,hu.2.trans_lt hs.2⟩).1.continuousAt.continuousWithinAt
  obtain ⟨t,ht',hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs.1.le) hh.abs
  apply (hm (right_mem_Icc.mpr hs.1.le)).trans
  rcases ht'.1.eq_or_lt with ht'₀|ht'₀
  · simpa only [← ht'₀,hf,abs_zero] using (pow_pos hs.1 k).le
  obtain ⟨u,hu,hu'⟩ := exists_hasDerivAt_eq_slope f g ht'₀ (hh.mono (Icc_subset_Icc_right ht'.2))
    (fun _ h' => (h ⟨h'.1,h'.2.trans (ht'.2.trans_lt hs.2)⟩).1)
  have hu₁ := hu.2.le.trans ht'.2
  have hb := (h (show u ∈ Ioo 0 δ from ⟨hu.1,hu₁.trans_lt hs.2⟩)).2
  have hm' : |f u| ≤ |f t| := hm ⟨hu.1.le,hu₁⟩
  have he' := hb.trans (add_le_add (mul_le_mul_of_nonneg_left hm' hc)
    (pow_le_pow_left₀ hu.1.le hu₁ k))
  rw [hu',hf,sub_zero,sub_zero,abs_div,abs_of_pos ht'₀,div_le_iff₀ ht'₀] at he'
  have h₁ := he'.trans (mul_le_mul_of_nonneg_left ht'.2
    (add_nonneg (mul_nonneg hc (abs_nonneg _)) (pow_pos hs.1 k).le))
  by_contra! hn
  have h₂ := mul_lt_mul_of_pos_right (add_lt_add_right hn (C*|f t|)) hs.1
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hi (abs_nonneg (f t))]

lemma crossing_smooth (hf : Puiseux f) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), DifferentiableAt ℝ f y :=
  (regular.scalar hf.known).mono fun _ h => h.differentiableAt

lemma shape_limit (S : Shape f) : Tendsto (deriv f) (𝓝[>] 0) (𝓝 0) :=
  fun _ h => small_powers S.pos (S.deriv_limit.eventually h)

lemma cost_power (k : ℕ) (C : ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), C*r^(k+1) ≤ r^k := by
  have ht : Tendsto (fun r : ℝ => C*r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul C
  filter_upwards [ht.eventually_le_const one_pos,self_mem_nhdsWithin] with r hh hr
  rw [pow_succ,mul_left_comm]
  exact mul_le_of_le_one_right (pow_pos hr k).le hh

end Cut
end System
end STLC3
