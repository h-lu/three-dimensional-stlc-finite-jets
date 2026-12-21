/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialBridge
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

def liftHeight (n : ℕ) (v : ℝ) := primitive n 1 1 v

@[simp] lemma lift_zero (n : ℕ) : liftHeight n 0 = 0 := by simp [liftHeight]

lemma lift_formula (n : ℕ) (v : ℝ) :
    liftHeight n v = ((1+v)^(n+1)-1)/((n:ℝ)+1) := by
  apply (eq_div_iff (by positivity)).mpr
  simpa only [mul_one,one_pow] using! factor n 1 1 v

lemma weighted (n : ℕ) (v t : ℝ) (hc : c ≠ 0) (he : d*c = b) :
    primitive n (b+b*v) c (d*t) = d*b^n*(liftHeight n (v+t)-liftHeight n v) := by
  apply mul_right_cancel₀ (mul_ne_zero (show (n:ℝ)+1 ≠ 0 by positivity) hc)
  rw [factor,lift_formula,lift_formula,show b+b*v + d*t*c = b*(1+(v+t)) by rw [← he]; ring,
    show b+b*v = b*(1+v) by ring,mul_pow,mul_pow]
  field_simp
  rw [← he]
  ring

lemma profile (x y z a b d v s t : ℝ) (hc : a*x^h ≠ 0) (hd : d*(a*x^h) = y) :
    rise h k n a b (d*t) ((x,y,z) + (0,y*v,s)) - ((x,y,z):Space) =
      (0,y*(v+t),s+(d*(b*x^k*y^n))*(liftHeight n (v+t)-liftHeight n v)) := by
  simp only [rise,Prod.mk_add_mk,Prod.mk_sub_mk,add_zero,sub_self,weighted n v t hc hd]
  rw [← hd]
  ext <;> ring

end PolynomialFlow
end FastSector

end STLC3
