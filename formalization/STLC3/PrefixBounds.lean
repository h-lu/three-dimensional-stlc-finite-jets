/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PrefixProducts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace PrefixForm
variable {ι α E : Type*} [Fintype ι] [LinearOrder ι] [Fintype α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {l t d : ι → ℝ} {C : ℝ} {k dk : ι → E}
    {Z : E →L[ℝ] ℝ} {z : ι → E →L[ℝ] ℝ}

lemma prefix_price (hl : ∀ i, 0 ≤ l i) (hm : Monotone l) (ht : ∀ i, 0 ≤ t i) (a : ι) :
    0 ≤ earlier (fun i => l i * t i) a ∧
    earlier (fun i => l i * t i) a ≤ before (fun i => l i * t i) a ∧
    before (fun i => l i * t i) a ≤ l a * ∑ i, t i := by
  unfold earlier before
  rw [Finset.mul_sum]
  refine ⟨Finset.sum_nonneg fun i _ => ?_,Finset.sum_le_sum fun i _ => ?_,
    Finset.sum_le_sum fun i _ => ?_⟩
  · split
    · exact mul_nonneg (hl i) (ht i)
    · exact le_rfl
  · have h := mul_nonneg (hl i) (ht i)
    split_ifs <;> first | exact le_rfl | exact h | order
  · split
    · next h => exact mul_le_mul_of_nonneg_right (hm h) (ht i)
    · exact mul_nonneg (hl a) (ht i)

lemma jump_bound (hl : ∀ i, 0 ≤ l i) (hm : Monotone l) (ht : ∀ i, 0 ≤ t i)
    (hT : ∑ i, t i ≤ 1) (hk : ∀ i, ‖k i‖ ≤ C)
    (hdk : ∀ i, ‖dk i‖ ≤ C*t i) (i : ι) :
    ‖jump (fun i => l i * t i) k dk i‖ ≤ 2*C*(l i*t i) := by
  obtain ⟨he,h₁,h₂⟩ := prefix_price hl hm ht i
  have hp := (h₁.trans h₂).trans (mul_le_of_le_one_right (hl i) hT)
  have hlt := mul_nonneg (hl i) (ht i)
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg he,
    abs_of_nonneg hlt]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hk i) hlt)
    (mul_le_mul hp (hdk i) (norm_nonneg _) (hl i))).trans_eq (by ring)

lemma row_bound {u : E →L[ℝ] ℝ} {a : E} {r s : ℝ}
    (hu : ‖u‖ ≤ r) (ha : ‖a‖ ≤ s) : |u a| ≤ r*s :=
  (u.le_opNorm a).trans (mul_le_mul hu ha (norm_nonneg _) ((norm_nonneg _).trans hu))

/-- l is the list of actual prices and t the positive Euler duration
increments. The estimates are permitted to vanish at omitted slots. -/
theorem matrix_nonneg (hl : ∀ i, 0 ≤ l i) (hm : Monotone l) (ht : ∀ i, 0 ≤ t i)
    (hd : ∀ i, 0 ≤ d i) (hC : 0 ≤ C) (hc : ∀ i, l i * t i ≤ C*d i)
    (hk : ∀ i, ‖k i‖ ≤ C) (hdk : ∀ i, ‖dk i‖ ≤ C*t i)
    (hz : ∀ i, ‖z i‖ ≤ C*t i) (hZ : ‖Z‖ * (2*C*C) ≤ 1/2)
    (hT : ∑ i, t i ≤ 1) (hS : 2*C*C*C*(∑ i, t i) ≤ 1/8) (p : α → ι) (x : α → ℝ) :
    0 ≤ eval (fun i j =>
      matrix d (jump (fun a => l a * t a) k dk) Z z (p i) (p j)) x := by
  let f := fun i => 2*C*C*C*t i
  have hv := jump_bound hl hm ht hT hk hdk
  refine nonneg hd (f := f) (fun i => mul_nonneg (by positivity) (ht i))
    (by simpa [f,Finset.mul_sum] using hS) ?_ ?_ p x
  · intro a
    refine (row_bound le_rfl (hv a)).trans ?_
    have hh := mul_le_mul_of_nonneg_left (hc a) (show 0 ≤ ‖Z‖*(2*C) by positivity)
    linarith [mul_le_mul_of_nonneg_right hZ (hd a)]
  intro a b hab
  have hh := row_bound (hz b) (hv a)
  have h₁ := mul_le_mul_of_nonneg_left (hc a) (show 0 ≤ C*t b*(2*C) from
    mul_nonneg (mul_nonneg hC (ht b)) (by positivity))
  have h₂ := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (hm hab.le) (ht b)).trans (hc b))
      (show 0 ≤ C*t a*(2*C) from mul_nonneg (mul_nonneg hC (ht a)) (by positivity))
  unfold f
  constructor <;> linarith

end PrefixForm
end STLC3
