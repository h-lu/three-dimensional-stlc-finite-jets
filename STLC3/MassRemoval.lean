/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MassComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion.Remove

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v q p a b : ℝ → E} {e : E} {t d m c δ η C r w : ℝ} {k K : ℝ → ℝ}


/-- Removal of the added control in an arbitrary normed space.
Time is normalized to [0,1]. Its factor is included in δ and k. -/
theorem estimate (hc : ContinuousOn k UnitTime) (hk : ∀ t ∈ UnitTime, 0 ≤ k t)
    (hm : ∀ t ∈ UnitTime, m ≤ k t) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hs : δ ≤ 1/2)
    (h₀ : q 0 = p 0)
    (hq : ∀ t ∈ UnitTime, HasDerivWithinAt q (a t) UnitTime t)
    (hp : ∀ t ∈ UnitTime, HasDerivWithinAt p (b t) UnitTime t)
    (hd : ∀ t ∈ UnitTime, ‖a t-b t-k t • e‖ ≤ η*k t+δ*‖q t-p t‖) :
    ∃ d : ℝ, 0 ≤ d ∧ m ≤ d ∧ ‖q 1-p 1-d • e‖ ≤ 2*(η+δ*‖e‖)*d := by
  obtain ⟨K,h⟩ := primitive hc hk hm
  let u := fun s => q s-p s-K s • e
  let v := fun s => a s-b s-k s • e
  have hu : u 0 = 0 := by simp [u,h₀,h.zero]
  have hv (s : ℝ) (ht : s ∈ UnitTime) : HasDerivWithinAt u (v s) UnitTime s :=
    ((hq _ ht).sub (hp _ ht)).sub (((h.derivative _ ht).smul_const e).hasDerivWithinAt)
  have h₁ : 1 ∈ UnitTime := right_mem_Icc.mpr zero_le_one
  refine ⟨_,h.positive _ h₁,h.lower,h.control hη hδ hs (norm_nonneg e) hu hv ?_ _ h₁⟩
  intro s ht
  have hh := norm_le_norm_sub_add (q s-p s) (K s • e)
  rw [norm_smul,Real.norm_of_nonneg (h.positive _ ht),mul_comm (K s)] at hh
  exact (hd s ht).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh hδ))

end Motion.Remove
end STLC3
