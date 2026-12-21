/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ComparableBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
variable {R : Type} [_root_.Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y z u v w a b c : R}

def Equiscale (x y : R) := x ≲ₐ y ∧ y ≲ₐ x
def Equivalent (x y : R) := x-y ≪ₐ y

scoped infix:50 " ≍ₐ " => STLC3.Scale.Equiscale
scoped infix:50 " ∼ₐ " => STLC3.Scale.Equivalent

omit [IsStrictOrderedRing R] in
@[refl] lemma comparable_self (x : R) : x ≍ₐ x := ⟨same _,same _⟩
omit [IsStrictOrderedRing R] in
@[symm] lemma Equiscale.symm (h : x ≍ₐ y) : y ≍ₐ x := ⟨h.2,h.1⟩
lemma Equiscale.trans (h : x ≍ₐ y) (k : y ≍ₐ z) : x ≍ₐ z :=
  ⟨h.1.trans k.1,k.2.trans h.2⟩
lemma Equiscale.mul (h : x ≍ₐ y) (k : u ≍ₐ v) : x*u ≍ₐ y*v := ⟨h.1.mul k.1,h.2.mul k.2⟩
lemma Equiscale.pow (h : x ≍ₐ y) (n : ℕ) : x^n ≍ₐ y^n := ⟨h.1.pow _,h.2.pow _⟩
lemma Equiscale.cancel (h : x*z ≍ₐ y*z) (hz : z ≠ 0) : x ≍ₐ y :=
  ⟨h.1.cancel hz,h.2.cancel hz⟩

lemma Equiscale.ne (h : x ≍ₐ y) (hy : y ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact hy h.2.zero

omit [IsStrictOrderedRing R] in
lemma Equivalent.error (h : x ∼ₐ y) : x-y ≪ₐ y := h
lemma Equivalent.size (h : x ∼ₐ y) : x ≍ₐ y := h.error.close
lemma Equivalent.upper (h : x ∼ₐ y) : x ≲ₐ y := h.size.1
lemma Equivalent.lower (h : x ∼ₐ y) : y ≲ₐ x := h.size.2

@[refl] lemma equivalent_self (x : R) : x ∼ₐ x := by
  rw [Equivalent,sub_self]; exact no_cost _

@[symm] lemma Equivalent.symm (h : x ∼ₐ y) : y ∼ₐ x := h.error.reverse.trans h.lower
lemma Equivalent.trans (h : x ∼ₐ y) (k : y ∼ₐ z) : x ∼ₐ z :=
  (h.error.trans k.upper).step k.error

lemma Equivalent.mul (h : x ∼ₐ y) (k : u ∼ₐ v) : x*u ∼ₐ y*v := by
  rw [Equivalent,show x*u-y*v = (x-y)*u + y*(u-v) by ring]
  exact (h.error.mul k.upper).add (k.error.mul_left y)

lemma Equivalent.mul_left (h : x ∼ₐ y) (z : R) : z*x ∼ₐ z*y := (equivalent_self z).mul h
lemma Equivalent.mul_right (h : x ∼ₐ y) (z : R) : x*z ∼ₐ y*z := h.mul (equivalent_self z)
lemma Equivalent.pow (h : x ∼ₐ y) (n : ℕ) : x^n ∼ₐ y^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

lemma Equivalent.cancel (h : x*z ∼ₐ y*z) (hz : z ≠ 0) : x ∼ₐ y := by
  rw [Equivalent,← sub_mul] at h
  exact h.cancel hz

lemma Equivalent.pos (h : x ∼ₐ y) (hy : 0 < y) : 0 < x := by
  have hh := (abs_lt.mp (h.error.lt hy)).1
  linarith

lemma Equivalent.neg (h : x ∼ₐ y) (hy : y < 0) : x < 0 := by
  have hh : -x ∼ₐ -y := by rw [Equivalent,neg_sub_neg,Faint.neg_right]; exact h.error.reverse
  exact neg_pos.mp (hh.pos (neg_pos.mpr hy))

lemma Equivalent.inv (h : x ∼ₐ y) : x⁻¹ ∼ₐ y⁻¹ := by
  by_cases hy : y = 0
  · rw [hy] at h ⊢
    rw [h.upper.zero]
  have hx := h.size.ne hy
  refine Equivalent.cancel ?_ (mul_ne_zero hx hy)
  rw [inv_mul_cancel_left₀ hx,mul_comm x y,inv_mul_cancel_left₀ hy]
  exact h.symm

lemma Equivalent.div (h : x ∼ₐ y) (k : u ∼ₐ v) : x/u ∼ₐ y/v := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul k.inv

end Scale

end STLC3
