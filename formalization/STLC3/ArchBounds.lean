/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Statement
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

/-- Big-O comparison in a linearly ordered field, including the zero scale. -/
def Dominated (x y : R) := ∃ n : ℕ, |x| ≤ (n : R)*|y|

/-- Little-o comparison. Also admits x = y = 0. -/
def Faint (x y : R) := ∀ n : ℕ, (n : R)*|x| ≤ |y|

scoped infix:50 " ≲ₐ " => STLC3.Scale.Dominated
scoped infix:50 " ≪ₐ " => STLC3.Scale.Faint

omit [IsStrictOrderedRing R] in
lemma weak (h : |x| ≤ |y|) : x ≲ₐ y := ⟨1,by simpa⟩

lemma below (hx : 0 ≤ x) (h : x ≤ y) : x ≲ₐ y :=
  weak (by rwa [abs_of_nonneg hx,abs_of_nonneg (hx.trans h)])

omit [IsStrictOrderedRing R] in
lemma via (h : |x| ≤ y) : x ≲ₐ y := weak (h.trans (le_abs_self _))

omit [IsStrictOrderedRing R] in
@[refl] lemma same (x : R) : x ≲ₐ x := weak le_rfl

@[simp] lemma no_cost (x : R) : (0 : R) ≪ₐ x := fun n => by simp

@[simp] lemma no_size (x : R) : (0 : R) ≲ₐ x := weak (by simp)

@[simp] lemma Dominated.abs_left : |x| ≲ₐ y ↔ x ≲ₐ y := by simp [Dominated]

@[simp] lemma Dominated.abs_right : x ≲ₐ |y| ↔ x ≲ₐ y := by simp [Dominated]

omit [IsStrictOrderedRing R] in
@[simp] lemma Dominated.neg_left : -x ≲ₐ y ↔ x ≲ₐ y := by simp [Dominated]

omit [IsStrictOrderedRing R] in
@[simp] lemma Dominated.neg_right : x ≲ₐ -y ↔ x ≲ₐ y := by simp [Dominated]

@[simp] lemma Faint.abs_left : |x| ≪ₐ y ↔ x ≪ₐ y := by simp [Faint]

@[simp] lemma Faint.abs_right : x ≪ₐ |y| ↔ x ≪ₐ y := by simp [Faint]

omit [IsStrictOrderedRing R] in
@[simp] lemma Faint.neg_left : -x ≪ₐ y ↔ x ≪ₐ y := by simp [Faint]

omit [IsStrictOrderedRing R] in
@[simp] lemma Faint.neg_right : x ≪ₐ -y ↔ x ≪ₐ y := by simp [Faint]

lemma Faint.bound (h : x ≪ₐ y) (n : ℕ) (hy : 0 ≤ y) :
    (n:R)*|x| ≤ y := by simpa only [abs_of_nonneg hy] using h n

omit [IsStrictOrderedRing R] in
lemma Faint.le (h : x ≪ₐ y) : |x| ≤ |y| := by simpa using h 1

omit [IsStrictOrderedRing R] in
lemma Faint.weak (h : x ≪ₐ y) : x ≲ₐ y := Scale.weak h.le

lemma Faint.lt (h : x ≪ₐ y) (hy : 0 < y) : |x| < y := by
  have he := h.bound 2 hy.le
  norm_num at he
  linarith

omit [IsStrictOrderedRing R] in
lemma smaller (h : ¬x ≲ₐ y) : y ≪ₐ x :=
  fun n => le_of_not_ge fun h' => h ⟨n,h'⟩

lemma Faint.not_ge (h : x ≪ₐ y) (hy : y ≠ 0) : ¬ y ≲ₐ x := by
  rintro ⟨n,hn⟩
  have he := h (n+1)
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at he
  have hx : |x| = 0 := by linarith [abs_nonneg x]
  rw [hx,mul_zero] at hn
  exact (abs_pos.mpr hy).not_ge hn

lemma Dominated.trans (h : x ≲ₐ y) (g : y ≲ₐ z) : x ≲ₐ z := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := g
  refine ⟨n*m,?_⟩
  rw [Nat.cast_mul,mul_assoc]
  exact hn.trans (mul_le_mul_of_nonneg_left hm (by positivity))

lemma Dominated.faint (h : x ≲ₐ y) (g : y ≪ₐ z) : x ≪ₐ z := by
  obtain ⟨m,hm⟩ := h
  intro n
  have he := g (n*m)
  rw [Nat.cast_mul,mul_assoc] at he
  exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans he

lemma Faint.trans (h : x ≪ₐ y) (g : y ≲ₐ z) : x ≪ₐ z := by
  obtain ⟨m,hm⟩ := g
  intro n
  have he := h ((m+1)*n)
  rw [Nat.cast_mul,mul_assoc] at he
  apply le_of_mul_le_mul_left _ (show (0:R) < ((m+1:ℕ):R) by positivity)
  exact he.trans (hm.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_succ m)) (abs_nonneg _)))

lemma Dominated.add (h : x ≲ₐ z) (g : y ≲ₐ z) : x+y ≲ₐ z := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := g
  refine ⟨n+m,?_⟩
  rw [Nat.cast_add,add_mul]
  exact (abs_add_le _ _).trans (add_le_add hn hm)

lemma Faint.add (h : x ≪ₐ z) (g : y ≪ₐ z) : x+y ≪ₐ z := by
  intro n
  have hf := (mul_le_mul_of_nonneg_left (abs_add_le x y) (Nat.cast_nonneg (α := R) n))
  rw [mul_add] at hf
  have h₁ := h (n+n)
  have h₂ := g (n+n)
  rw [Nat.cast_add,add_mul] at h₁ h₂
  linarith

lemma Dominated.sub (h : x ≲ₐ z) (g : y ≲ₐ z) : x-y ≲ₐ z := by
  rw [sub_eq_add_neg]
  exact h.add (neg_left.mpr g)

lemma Faint.sub (h : x ≪ₐ z) (g : y ≪ₐ z) : x-y ≪ₐ z := by
  rw [sub_eq_add_neg]
  exact h.add (neg_left.mpr g)

lemma Dominated.mul (h : x ≲ₐ y) (g : z ≲ₐ w) : x*z ≲ₐ y*w := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := g
  refine ⟨n*m,?_⟩
  rw [Nat.cast_mul,abs_mul,abs_mul,mul_mul_mul_comm]
  exact mul_le_mul hn hm (abs_nonneg _) (by positivity)

lemma Faint.mul_right (h : x ≪ₐ y) (z : R) : x*z ≪ₐ y*z := by
  intro n
  rw [abs_mul,abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h n) (abs_nonneg _)

lemma Faint.mul_left (h : x ≪ₐ y) (z : R) : z*x ≪ₐ z*y := by
  rw [mul_comm z,mul_comm z]
  exact h.mul_right _

lemma Dominated.mul_faint (h : x ≲ₐ y) (g : z ≪ₐ w) : x*z ≪ₐ y*w :=
  (h.mul (same z)).faint (g.mul_left _)

lemma Faint.mul (h : x ≪ₐ y) (g : z ≲ₐ w) : x*z ≪ₐ y*w :=
  (h.mul_right z).trans ((same _).mul g)

end Scale
end STLC3
