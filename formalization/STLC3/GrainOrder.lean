/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CompleteThread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
open Tame.Preparation
variable {x y : Value tiny} {t s : ℝ} {n : ℕ}

def HasOrder (x : Value tiny) (t : ℝ) :=
  ∃ m n : ℕ, x*grain^n ≍ₐ grain^m ∧ t = (m:ℝ)-n

namespace HasOrder

lemma of_pow (h : x ≍ₐ grain^n) : HasOrder x n :=
  ⟨n,0,by rwa [pow_zero,mul_one],by simp⟩

lemma one : HasOrder 1 0 := by
  simpa only [Nat.cast_zero] using of_pow (n := 0) (x := 1) (by rw [pow_zero])

lemma congr (h : HasOrder x t) (he : y ≍ₐ x) : HasOrder y t := by
  obtain ⟨m,n,hh,rfl⟩ := h
  exact ⟨_,_,(he.mul (comparable_self _)).trans hh,rfl⟩

lemma mul (h : HasOrder x t) (g : HasOrder y s) : HasOrder (x*y) (t+s) := by
  obtain ⟨m,n,hh,rfl⟩ := h
  obtain ⟨a,b,hg,rfl⟩ := g
  refine ⟨m+a,n+b,?_,by push_cast; ring⟩
  rw [pow_add,pow_add,mul_mul_mul_comm]
  exact hh.mul hg

lemma pow (h : HasOrder x t) (k : ℕ) : HasOrder (x^k) (k*t) := by
  obtain ⟨m,n,hh,rfl⟩ := h
  refine ⟨m*k,n*k,?_,by push_cast; ring⟩
  rw [pow_mul,pow_mul,← mul_pow]
  exact hh.pow k

lemma ne (h : HasOrder x t) : x ≠ 0 := by
  obtain ⟨m,n,hh,_⟩ := h
  exact (mul_ne_zero_iff.mp (hh.ne (pow_ne_zero _ grain_pos.ne'))).1

lemma inv (h : HasOrder x t) : HasOrder x⁻¹ (-t) := by
  have hx := h.ne
  obtain ⟨m,n,hh,rfl⟩ := h
  refine ⟨n,m,?_,by ring⟩
  have hu := (comparable_self x⁻¹).mul hh.symm
  rwa [inv_mul_cancel_left₀ hx] at hu

lemma div (h : HasOrder x t) (g : HasOrder y s) : HasOrder (x/y) (t-s) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact h.mul g.inv

lemma ge (h : HasOrder x t) (g : HasOrder y s) (he : x ≲ₐ y) : s ≤ t := by
  obtain ⟨m,n,hh,rfl⟩ := h
  obtain ⟨a,b,hg,rfl⟩ := g
  have ht : grain^(m+b) ≲ₐ grain^(a+n) := by
    rw [pow_add,pow_add]
    apply (hh.2.mul_right _).trans
    rw [mul_right_comm]
    exact (((he.mul_right _).trans hg.1).mul_right _)
  have hu : (a:ℝ)+n ≤ (m:ℝ)+b := by exact_mod_cast grain_index ht
  linarith

lemma eq (h : HasOrder x t) (g : HasOrder y s) (he : x ≍ₐ y) : t = s :=
  le_antisymm (g.ge h he.2) (h.ge g he.1)

end HasOrder
end Scale

end STLC3
