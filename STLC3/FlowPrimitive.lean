/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FlowScaledTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open MonotoneChart
namespace PolynomialFlow

variable {h k n : ℕ} {a b c d t u v : ℝ}

def primitive (n : ℕ) (b c t : ℝ) :=
  (∑ i ∈ Finset.range (n+1), (b+t*c)^i * b^(n-i)) * t / ((n:ℝ)+1)

@[simp] lemma start (n : ℕ) (b c : ℝ) : primitive n b c 0 = 0 := by simp [primitive]

lemma factor (n : ℕ) (b c t : ℝ) :
    primitive n b c t * (((n:ℝ)+1)*c) = (b+t*c)^(n+1)-b^(n+1) := by
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have he := geom_sum₂_mul (b+t*c) b (n+1)
  rw [Nat.add_sub_cancel,add_sub_cancel_left] at he
  rw [primitive,← he]
  field_simp

lemma at_zero (n : ℕ) (b t : ℝ) : primitive n b 0 t = t*b^n := by
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have he := geom_sum₂_self b (n+1)
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at he
  rw [primitive,mul_zero,add_zero,he]
  field_simp

lemma increment (n : ℕ) (b c t u : ℝ) :
    primitive n b c t + primitive n (b+t*c) c u = primitive n b c (t+u) := by
  by_cases hc : c = 0
  · simp [hc,at_zero,add_mul]
  apply mul_right_cancel₀ (mul_ne_zero (show (n:ℝ)+1 ≠ 0 by positivity) hc)
  rw [add_mul,factor,factor,factor,add_mul,← add_assoc]
  ring

lemma rate (n : ℕ) (b c t : ℝ) :
    HasDerivAt (primitive n b c) ((b+t*c)^n) t := by
  by_cases hc : c = 0
  · subst c
    simp only [show primitive n b 0 = fun t => t*b^n from funext (at_zero n b),
      mul_zero,add_zero]
    simpa only [one_mul] using (hasDerivAt_id' t).mul_const (b^n)
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have he : primitive n b c = fun t =>
      ((b+t*c)^(n+1)-b^(n+1))/(((n:ℝ)+1)*c) :=
    funext fun t => (eq_div_iff (mul_ne_zero hn hc)).mpr (factor n b c t)
  rw [he]
  refine (((((hasDerivAt_id' t).mul_const c).const_add b).pow (n+1)).sub_const
    (b^(n+1))).div_const _ |>.congr_deriv ?_
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,one_mul]
  field_simp

lemma moving (n : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y z w : E → ℝ} (hy : Differentiable ℝ y) (hz : Differentiable ℝ z)
    (hw : Differentiable ℝ w) :
    Differentiable ℝ (fun p => primitive n (y p) (z p) (w p)) := by
  unfold primitive
  fun_prop

end PolynomialFlow
end FastSector

end STLC3
