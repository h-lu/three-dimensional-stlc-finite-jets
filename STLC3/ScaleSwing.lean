/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaleSame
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

omit [IsStrictOrderedRing R] in
lemma Faint.swap (h : x*y ≪ₐ z) : y*x ≪ₐ z := by rwa [mul_comm]
lemma Faint.abs_mul (h : x*y ≪ₐ z) : |x| * y ≪ₐ z := by simpa only [Faint,_root_.abs_mul,abs_abs] using h
lemma Faint.mul_abs (h : x*y ≪ₐ z) : x*|y| ≪ₐ z := h.swap.abs_mul.swap
lemma Faint.unit_mul (h : x ≲ₐ 1) (g : y ≪ₐ z) : x*y ≪ₐ z := by
  simpa only [one_mul] using h.mul_faint g

lemma Faint.absorb (h : x ≪ₐ |y|+|z|) (hz : z ≲ₐ x) : x ≪ₐ y := by
  by_cases he : z ≲ₐ y
  · exact h.trans (abs_sum (same _) he)
  have hh := h.trans (abs_sum (smaller he).weak (same _))
  exact (hh.not_ge (by intro hz'; rw [hz'] at he; exact he (no_size _)) hz).elim

lemma Faint.shift (h : x-y ≪ₐ |z|+|w|) (hy : y ≲ₐ w) (hz : z ≲ₐ x) : x ≲ₐ w := by
  by_contra hn
  have hs := smaller hn
  have hd := h.trans ((Dominated.abs_left.mpr hz).add (Faint.abs_left.mpr hs).weak)
  exact hn (hd.reverse.close.2.trans hy)

lemma Faint.move (h : x-y ≪ₐ |x|+|y|) : x ∼ₐ y :=
  h.trans ((Dominated.abs_left.mpr (h.shift (same _) (same _))).add (by simp [same]))

lemma Faint.sum_small (h : x ≪ₐ z) (hy : y ≪ₐ z) : |x|+|y| ≪ₐ z :=
  (Faint.abs_left.mpr h).add (Faint.abs_left.mpr hy)

lemma Dominated.sum_bound (h : x ≲ₐ z) (hy : y ≲ₐ z) : |x|+|y| ≲ₐ z :=
  (Dominated.abs_left.mpr h).add (Dominated.abs_left.mpr hy)

lemma Equiscale.add (h : x ≍ₐ y) (k : u ≍ₐ v) : |x|+|u| ≍ₐ |y|+|v| :=
  ⟨Dominated.sum_bound (h.1.trans (left_abs _ _)) (k.1.trans (right_abs _ _)),
    Dominated.sum_bound (h.2.trans (left_abs _ _)) (k.2.trans (right_abs _ _))⟩

lemma Equivalent.add (h : x ∼ₐ y) (k : u ∼ₐ v) (hy : 0 ≤ y) (hv : 0 ≤ v) :
    x+u ∼ₐ y+v := by
  rw [Equivalent,add_sub_add_comm]
  exact (h.error.trans (first hy hv)).add (k.error.trans (last hy hv))

omit [IsStrictOrderedRing R] in
lemma Faint.equivalent_add (h : x ≪ₐ y) : x + y ∼ₐ y := by
  rw [Equivalent,add_sub_cancel_right]
  exact h

omit [IsStrictOrderedRing R] in
lemma Faint.equivalent_sub (h : x ≪ₐ y) : y - x ∼ₐ y := by
  rw [Equivalent,sub_right_comm,sub_self,zero_sub,Faint.neg_left]
  exact h

end Scale

end STLC3
