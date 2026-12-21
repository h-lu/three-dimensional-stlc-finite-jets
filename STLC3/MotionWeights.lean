/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MotionDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion

variable {ι : Type*} [Fintype ι] {m : ℕ} {v : ι → Input m}
    {a b : Coeff ι} {X : System m} {l A : ℝ} {x y : State}

/-- The bounded fast profile includes any extra scalar factor. -/
def weights (a b : Coeff ι) (l : ℝ) (x : State) := l • (a + ‖x‖ • b)

structure Parts (X : System m) (v : ι → Input m) (A : ℝ) (a b : Coeff ι) : Prop where
  slow : Slow X v a
  left : ‖a‖ ≤ A
  right : ‖b‖ ≤ A

namespace Parts

variable (h : Parts X v A a b)
include h

lemma weight_bound (l : ℝ) (hx : ‖x‖ ≤ 1) : ‖weights a b l x‖ ≤ |l| * (2*A) := by
  rw [weights,norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),two_mul]
  exact add_le_add h.left ((mul_le_of_le_one_left (norm_nonneg _) hx).trans h.right)

lemma weight_lip (l : ℝ) (x y : State) :
    ‖weights a b l x - weights a b l y‖ ≤ |l| * (A*‖x-y‖) := by
  rw [weights,weights,← smul_sub,add_sub_add_left_eq_sub,← sub_smul,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_comm A]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (abs_norm_sub_norm_le x y) h.right (norm_nonneg _) (norm_nonneg _)) (abs_nonneg _)

lemma weight_zero (l : ℝ) : Slow X v (weights a b l 0) := by
  intro i
  rcases h.slow i with hi|hi
  · exact Or.inl hi
  right
  simp [weights,hi]

lemma slow_bound {i : ι} (hv : InCube (v i)) (t : ℝ) (hy : ‖y‖ ≤ X.region.r) :
    ‖atTime a i t • X.velocity (v i) y‖ ≤ A*(X.region.K*‖y‖) := by
  rcases h.slow i with hi|hi
  · have hs := X.region.lip hv hy (p := 0) (by simpa using X.region.rpos.le)
    rw [hi,sub_zero,sub_zero] at hs
    rw [norm_smul]
    exact mul_le_mul (((a i).norm_coe_le_norm _).trans ((norm_le_pi_norm _ i).trans h.left))
      hs (norm_nonneg _) ((norm_nonneg _).trans h.left)
  simp only [atTime,hi,ContinuousMap.zero_apply,zero_smul,norm_zero]
  exact mul_nonneg ((norm_nonneg _).trans h.left) (mul_nonneg X.region.Kpos.le (norm_nonneg _))

lemma term_bound {i : ι} (hv : InCube (v i)) (l : ℝ) (t : ℝ) (hy : ‖y‖ ≤ X.region.r)
    (hx : ‖x‖ ≤ 2*‖y‖) : ‖atTime (weights a b l x) i t • X.velocity (v i) y‖ ≤
      (A*(X.region.K+2*X.region.M))*|l| * ‖y‖ := by
  have hb : ‖atTime b i t • X.velocity (v i) y‖ ≤ A*X.region.M := by
    rw [norm_smul]
    exact mul_le_mul (((b i).norm_coe_le_norm _).trans ((norm_le_pi_norm _ i).trans h.right))
      (X.region.speed hv hy) (norm_nonneg _) ((norm_nonneg _).trans h.right)
  have he : atTime (weights a b l x) i t = l * (atTime a i t + ‖x‖ * atTime b i t) := rfl
  rw [he,mul_smul,add_smul,mul_smul,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)).trans ?_
  rw [norm_smul ‖x‖,Real.norm_of_nonneg (norm_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (add_le_add (h.slow_bound hv t hy)
    (mul_le_mul hx hb (norm_nonneg _) (by positivity))) (abs_nonneg _)).trans_eq ?_
  ring

lemma rhs_bound (hv : ∀ i, InCube (v i)) (l : ℝ) (t : ℝ) (q : PathSpace)
    (hy : ‖q‖ ≤ X.region.r) (hx : ‖x‖ ≤ 2*‖Average.extPath q t‖) :
    ‖rhs v X (weights a b l x) q t‖ ≤
      ((Fintype.card ι:ℝ)*(A*(X.region.K+2*X.region.M)))*|l| * ‖Average.extPath q t‖ := by
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum fun i _ => h.term_bound (hv i) l t
    ((q.norm_coe_le_norm _).trans hy) hx).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold Average.extPath
  ring

end Parts
end Motion
end STLC3
