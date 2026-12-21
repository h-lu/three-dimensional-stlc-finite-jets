/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PackLipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame


namespace Preparation
variable {β : Type} {V : Ultrafilter β} {f g : ℝ → ℝ} {d x C : ℝ}

lemma error_growth (hC : 0 < C) (hd : 0 < d) (hx : C*|x| ≤ 1/2) (hf : f 0 = 0)
    (he : ∀ t : ℝ, |t| ≤ |x| → HasDerivAt f (g t) t ∧ |g t| ≤ C*(d + |f t|)) :
    |f x| ≤ (2*C*|x|)*d := by
  let I := Icc (-|x|) |x|
  have h₀ : (0:ℝ) ∈ I := abs_le.mp (by simp)
  have hc : ContinuousOn f I := fun t ht =>
    (he t (abs_le.mpr ht)).1.continuousAt.continuousWithinAt
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h₀⟩ hc.abs
  have h₁ := (convex_Icc (-|x|) |x|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := g) (C := C*(d+|f a|))
    (fun t ht => (he t (abs_le.mpr ht)).1.hasDerivWithinAt)
    (fun t ht => (he t (abs_le.mpr ht)).2.trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hm ht)) hC.le)) h₀ ha
  rw [hf,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ha) (by positivity))
  apply (show |f x| ≤ |f a| from hm (abs_le.mp le_rfl)).trans
  linarith only [h₂,mul_le_mul_of_nonneg_right hx (abs_nonneg (f a))]

lemma error_limit {p q : β × ℝ → ℝ} {a : β → ℝ} (hC : 0 < C)
    (ha : ∀ᶠ i in V, 0 < a i) (hp : ∀ᶠ i in V, p (i,0) = 0)
    (he : ∀ᶠ z in box V ℝ, HasDerivAt (fun t => p (z.1,t)) (q z) z.2 ∧
      |q z| ≤ C*(a z.1 + |p z|)) :
    Tendsto (fun z => p z / a z.1) (box V ℝ) (𝓝 0) := by
  obtain ⟨r,hr,h⟩ := box_bound he
  have hs : Tendsto (@Prod.snd β ℝ) (box V ℝ) (𝓝 0) := tendsto_snd
  have ht : Tendsto (fun z : β × ℝ => 2*C*|z.2|) (box V ℝ) (𝓝 0) :=
    by simpa using hs.abs.const_mul (2*C)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [tendsto_fst.eventually ha,tendsto_fst.eventually hp,
    tendsto_fst.eventually h,hs.norm.eventually_lt_const (by simpa using hr : ‖(0:ℝ)‖ < r),
    (hs.abs.const_mul C).eventually_le_const (by simp : C*|(0:ℝ)| < 1/2)]
    with z hd hf he hz hx
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  exact error_growth (f := fun t => p (z.1,t)) (g := fun t => q (z.1,t))
    hC hd hx hf (fun t ht => he t (lt_of_le_of_lt ht hz))

end Preparation
end Tame
end STLC3
