/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PrefixIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace PrefixForm

variable {ι α E : Type*} [Fintype ι] [LinearOrder ι] [Fintype α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma square_bound {a b z : ℝ} (ha : |z| ≤ a) (hb : |z| ≤ b) (s t : ℝ) :
    z * (s-t)^2 ≤ 2 * (a*s^2 + b*t^2) := by
  have h₁ := mul_le_mul_of_nonneg_right (le_abs_self z) (sq_nonneg (s-t))
  have h₂ := mul_le_mul_of_nonneg_left
    (show (s-t)^2 ≤ 2*(s^2+t^2) by nlinarith [sq_nonneg (s+t)]) (abs_nonneg z)
  linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg s),
    mul_le_mul_of_nonneg_right hb (sq_nonneg t)]

omit [LinearOrder ι] in
lemma interval_budget (d f S : ι → ℝ) :
    (∑ a, ∑ b, 2 * (d a * f b * (S a)^2 + d b * f a * (S b)^2)) =
      4 * (∑ a, f a) * (∑ a, d a * (S a)^2) := by
  let H := fun a b => d a * f b * (S a)^2
  have hr : (∑ a, ∑ b, H a b) = (∑ a, f a) * (∑ a, d a * (S a)^2) := by
    rw [mul_comm,Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by dsimp [H]; ring
  have hr' : (∑ a, ∑ b, H b a) = _ := (Finset.sum_comm (f := fun a b => H b a)).trans hr
  change (∑ a, ∑ b, 2 * (H a b + H b a)) = _
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,hr,hr']
  ring

variable {d f : ι → ℝ} {v : ι → E} {Z : E →L[ℝ] ℝ} {z : ι → E →L[ℝ] ℝ}

/-- A sufficient quantitative bound on the increments on the whole
list of cuts, independent of the size of the prefix coefficients. -/
theorem nonneg (hd : ∀ a, 0 ≤ d a) (hf : ∀ a, 0 ≤ f a) (ht : ∑ a, f a ≤ 1/8)
    (hZ : ∀ a, |Z (v a)| ≤ d a / 2)
    (hz : ∀ a b, a < b → |z b (v a)| ≤ d a * f b ∧ |z b (v a)| ≤ d b * f a)
    (p : α → ι) (x : α → ℝ) :
    0 ≤ eval (fun i j => matrix d v Z z (p i) (p j)) x := by
  let S := fun a => dot (tail p a) x
  let P := ∑ a, d a * (S a)^2
  have hp : 0 ≤ P := Finset.sum_nonneg (fun a _ => mul_nonneg (hd a) (sq_nonneg _))
  have he : (1/2:ℝ) * P ≤ ∑ a, (d a + Z (v a)) * (S a)^2 := by
    rw [show P = _ from rfl,Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hZ a)).1]) (sq_nonneg _)
  rw [identity,sub_nonneg]
  refine le_trans ?_ he
  refine le_trans ?_ (show 4 * (∑ a, f a) * P ≤ 1/2 * P from
    mul_le_mul_of_nonneg_right (by linarith) hp)
  unfold P
  rw [← interval_budget]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  apply square_bound
  · split
    · next h => exact (hz _ _ h).1
    · rw [abs_zero]; exact mul_nonneg (hd _) (hf _)
  · split
    · next h => exact (hz _ _ h).2
    · rw [abs_zero]; exact mul_nonneg (hd _) (hf _)

end PrefixForm
end STLC3
