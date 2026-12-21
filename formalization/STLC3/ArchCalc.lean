/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ArchBounds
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


lemma Dominated.zero (h : x ≲ₐ 0) : x = 0 := by
  obtain ⟨n,hn⟩ := h
  simpa using hn

lemma Dominated.div (h : x ≲ₐ y*z) (hz : z ≠ 0) : x/z ≲ₐ y := by
  simpa only [div_eq_mul_inv,mul_assoc,mul_inv_cancel₀ hz,mul_one] using
    h.mul (same z⁻¹)

lemma Faint.div (h : x ≪ₐ y*z) (hz : z ≠ 0) : x/z ≪ₐ y := by
  simpa only [div_eq_mul_inv,mul_assoc,mul_inv_cancel₀ hz,mul_one] using
    h.mul_right z⁻¹

lemma Dominated.cancel (h : x*z ≲ₐ y*z) (hz : z ≠ 0) : x ≲ₐ y := by
  simpa only [mul_div_cancel_right₀ _ hz] using h.div hz

lemma Faint.cancel (h : x*z ≪ₐ y*z) (hz : z ≠ 0) : x ≪ₐ y := by
  simpa only [mul_div_cancel_right₀ _ hz] using h.div hz

lemma Dominated.mul_left (h : x ≲ₐ y) (z : R) : z*x ≲ₐ z*y := (same z).mul h

lemma Dominated.mul_right (h : x ≲ₐ y) (z : R) : x*z ≲ₐ y*z := h.mul (same z)

lemma Dominated.mul_bound (h : x ≲ₐ y) (g : z ≲ₐ 1) : x*z ≲ₐ y := by
  simpa only [mul_one] using h.mul g

lemma Faint.mul_bound (h : x ≪ₐ y) (g : z ≲ₐ 1) : x*z ≪ₐ y := by
  simpa only [mul_one] using h.mul g

lemma Dominated.mul_small (h : x ≲ₐ y) (g : z ≪ₐ 1) : x*z ≪ₐ y := by
  simpa only [mul_one] using h.mul_faint g

lemma Dominated.bounded (h : x ≲ₐ 1) (z : R) : x*z ≲ₐ z := by
  simpa only [one_mul] using h.mul_right z

lemma Faint.bounded (h : x ≪ₐ 1) (z : R) : x*z ≪ₐ z := by
  simpa only [one_mul] using h.mul_right z

lemma first (hx : 0 ≤ x) (hy : 0 ≤ y) : x ≲ₐ x+y := below hx (le_add_of_nonneg_right hy)

lemma last (hx : 0 ≤ x) (hy : 0 ≤ y) : y ≲ₐ x+y := below hy (le_add_of_nonneg_left hx)

lemma Dominated.take (h : x ≲ₐ y+z) (hy : y ≲ₐ u) (hz : z ≲ₐ u) : x ≲ₐ u :=
  h.trans (hy.add hz)

lemma Dominated.take_faint (h : x ≲ₐ y+z) (hy : y ≪ₐ u) (hz : z ≪ₐ u) : x ≪ₐ u :=
  h.faint (hy.add hz)

lemma Dominated.absorb (h : x ≲ₐ y+z) (hz : z ≪ₐ x) : x ≲ₐ y := by
  by_cases e : x = 0
  · simp [e]
  by_contra he
  exact ((smaller he).add hz).not_ge e h

lemma Faint.close (h : x-y ≪ₐ y) : x ≲ₐ y ∧ y ≲ₐ x := by
  have h₁ := h.weak.add (same y)
  rw [sub_add_cancel] at h₁
  have h₂ : y ≲ₐ x+ -(x-y) := by ring_nf; exact same _
  exact ⟨h₁,h₂.absorb (neg_left.mpr h)⟩

lemma Faint.near (h : x-y ≪ₐ z) (hz : 0 ≤ z) :
    |x| ≤ |y|+z := by
  have he := h.le
  rw [abs_of_nonneg hz] at he
  linarith [(abs_sub_abs_le_abs_sub x y).trans he]

omit [IsStrictOrderedRing R] in
lemma Faint.reverse (h : x-y ≪ₐ z) : y-x ≪ₐ z := by
  rw [← neg_sub,neg_left]
  exact h

lemma Faint.step (h : x-y ≪ₐ z) (g : y-u ≪ₐ z) : x-u ≪ₐ z := by
  simpa only [sub_add_sub_cancel] using h.add g

lemma finite_scalar (n : ℕ) : (n:R) ≲ₐ 1 := ⟨n,by simp⟩

lemma unit_of_ne (h : x ≠ 0) : ¬ x ≪ₐ x :=
  fun he => he.not_ge h (same _)

lemma sq_mono (h : x ≲ₐ y) : x^2 ≲ₐ y^2 := by simpa only [sq] using h.mul h

lemma Faint.of_sq (h : x^2 ≪ₐ y^2) : x ≪ₐ y := by
  by_cases hy : y = 0
  · have he := h.weak
    rw [hy,zero_pow (by decide : 2 ≠ 0)] at he
    simp [sq_eq_zero_iff.mp he.zero]
  exact smaller fun h' => h.not_ge (pow_ne_zero _ hy) (sq_mono h')

end Scale
end STLC3
