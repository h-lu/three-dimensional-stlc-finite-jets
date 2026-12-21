/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PrefixForm
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace PrefixForm

variable {ι α E : Type*} [Fintype ι] [LinearOrder ι] [Fintype α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In the notation of Appendix N, d = Δ B̂, v = Δ(B k), Z is
the terminal value of Z*, and z its successive differences. -/
def matrix (d : ι → ℝ) (v : ι → E) (Z : E →L[ℝ] ℝ) (z : ι → E →L[ℝ] ℝ)
    (i j : ι) :=
  before d (min i j) + (Z - after z (max i j)) (before v (min i j))

variable (d : ι → ℝ) (v : ι → E) (Z : E →L[ℝ] ℝ) (z : ι → E →L[ℝ] ℝ) (p : α → ι)

omit [Fintype α] in
lemma matrix_expand (i j : α) :
    matrix d v Z z (p i) (p j) =
      (∑ a, outer (d a + Z (v a)) (tail p a) i j) -
      ∑ a, ∑ b, outer (if a < b then z b (v a) else 0) (tail p a - tail p b) i j := by
  rw [matrix,before,before,map_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [tail_square,interval_square]
  by_cases ha : a ≤ min (p i) (p j)
  · simp only [ha,ite_true,after,sub_apply,sum_apply,add_sub_assoc]
    congr 2
    apply Finset.sum_congr rfl
    intro b _
    split <;> rfl
  simp [ha]

theorem identity (x : α → ℝ) :
    eval (fun i j => matrix d v Z z (p i) (p j)) x =
      (∑ a, (d a + Z (v a)) * (dot (tail p a) x)^2) -
      ∑ a, ∑ b, (if a < b then z b (v a) else 0) *
        (dot (tail p a) x - dot (tail p b) x)^2 := by
  simp only [matrix_expand d v Z z p]
  rw [eval_sub,eval_sum,eval_sum]
  simp only [eval_sum,eval_outer,dot_sub]

end PrefixForm
end STLC3
