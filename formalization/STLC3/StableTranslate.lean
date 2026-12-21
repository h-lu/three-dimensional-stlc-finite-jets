/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PackTranslate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α : Type} {u : Ultrafilter α}
    {V E H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f g : α × V → ℝ} {p : α × V → E} {q : α × V → H}
    {a b c : α → ℝ} {A : E} {B : H} {C : ℝ}


lemma Stable.constant (u : Ultrafilter α) (a : α → ℝ) (V : Type)
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Stable u (fun z : α × V => a z.1) :=
  ⟨_,pack_const u V 1,tendsto_const_nhds,Eventually.of_forall fun _ => (mul_one _).symm⟩

omit [NormedSpace ℝ V] in
lemma box_fixed {Q : α × V → Prop} (h : ∀ᶠ z in box u V, Q z) :
    ∀ᶠ v in 𝓝 (0:V), ∀ᶠ i in u, Q (i,v) := by
  obtain ⟨r,hr,hh⟩ := box_bound h
  filter_upwards [ball_mem_nhds (0:V) hr] with v hv
  exact hh.mono fun _ hi => hi _ (by simpa using hv)

lemma Stable.small_ratio (hf : Stable u f) (hg : Stable u g)
    (hp : ∀ᶠ i in u, 0 < g (i,0))
    (h : Tendsto (fun i => f (i,0)/g (i,0)) (u : Filter α) (𝓝 0)) :
    ∀ᶠ v in 𝓝 (0:V), Tendsto (fun i => f (i,v)/g (i,v)) (u : Filter α) (𝓝 0) := by
  filter_upwards [box_fixed hf.comparable,box_fixed hg.comparable] with v h₁ h₂
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (g := fun i => 4*|f (i,0)/g (i,0)|)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ (by simpa using h.abs.const_mul 4)
  filter_upwards [h₁,h₂,hp] with i h₁ h₂ hp
  have h₀ : 0 < |g (i,0)| := abs_pos.mpr hp.ne'
  have hv := (half_pos h₀).trans_le h₂.1
  rw [Real.norm_eq_abs,abs_div,abs_div,div_le_iff₀ hv,← mul_div_assoc,div_mul_eq_mul_div,
    le_div_iff₀ h₀]
  linarith only [mul_le_mul_of_nonneg_right h₁.2 h₀.le,
    mul_le_mul_of_nonneg_left h₂.1 (abs_nonneg (f (i,0)))]

end Tame.Preparation
end STLC3
