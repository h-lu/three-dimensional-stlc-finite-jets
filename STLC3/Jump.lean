/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Analysis.Polynomial.SignRight
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Sturm

open Polynomial

def sgn (t : ℝ) : ℝ := (SignType.sign t : ℝ)

@[simp] lemma sgn_zero : sgn 0 = 0 := by simp [sgn]
@[simp] lemma sgn_one : sgn 1 = 1 := by simp [sgn]

lemma sgn_mul (x y : ℝ) : sgn (x*y) = sgn x * sgn y := by simp [sgn,sign_mul]

def right (x : ℝ) (p : ℝ[X]) : ℝ := (signRight x p : ℝ)

def left (x : ℝ) (p : ℝ[X]) : ℝ := right (-x) (p.comp (-X))

def jump (x : ℝ) (p : ℝ[X]) : ℝ := right x p - left x p

variable {p q : ℝ[X]} {x : ℝ}

lemma mirror_ne (hp : p ≠ 0) : p.comp (-X) ≠ 0 := by
  intro h
  have he := congrArg (fun q : ℝ[X] => q.comp (-X)) h
  simp only [comp_assoc,neg_comp,X_comp,neg_neg,comp_X,zero_comp] at he
  exact hp he

lemma eventually_right (x : ℝ) (p : ℝ[X]) : ∀ᶠ y in 𝓝[>] x, sgn (p.eval y) = right x p := by
  filter_upwards [eventually_sign_eq_signRight x p] with y hy
  rw [sgn,hy,right]

lemma eventually_left (x : ℝ) (p : ℝ[X]) : ∀ᶠ y in 𝓝[<] x, sgn (p.eval y) = left x p := by
  filter_upwards [tendsto_neg_nhdsLT.eventually (eventually_right (-x) (p.comp (-X)))] with y hy
  simpa only [eval_comp,eval_neg,eval_X,neg_neg,left] using hy

lemma right_mul (x : ℝ) (p q : ℝ[X]) : right x (p*q) = right x p * right x q := by
  simp [right,signRight_mul]

lemma left_mul (x : ℝ) (p q : ℝ[X]) : left x (p*q) = left x p * left x q := by
  simp only [left,mul_comp,right_mul]

lemma right_ne (h : p.eval x ≠ 0) : right x p = sgn (p.eval x) := by
  rw [right,signRight_of_eval_ne_zero h,sgn]

lemma left_ne (h : p.eval x ≠ 0) : left x p = sgn (p.eval x) := by
  have he : (p.comp (-X)).eval (-x) = p.eval x := by simp
  rw [left,right_ne (he.trans_ne h),he]

@[simp] lemma right_zero (x : ℝ) : right x 0 = 0 := by simp [right]
@[simp] lemma left_zero (x : ℝ) : left x 0 = 0 := by simp [left]
@[simp] lemma jump_zero (x : ℝ) : jump x 0 = 0 := by simp [jump]

lemma jump_ne (h : p.eval x ≠ 0) : jump x p = 0 := by
  rw [jump,right_ne h,left_ne h,sub_self]

lemma jump_square (x : ℝ) (hp : p ≠ 0) (q : ℝ[X]) : jump x (p*p*q) = jump x q := by
  have h₁ : right x (p*p) = 1 := by rw [right,signRight_mul_self hp,SignType.coe_one]
  have h₂ : left x (p*p) = 1 := by
    rw [left,mul_comp,right,signRight_mul_self (mirror_ne hp),SignType.coe_one]
  rw [jump,right_mul,left_mul,h₁,h₂,one_mul,one_mul]
  rfl

lemma right_deriv (hp : p ≠ 0) (h : p.eval x = 0) : right x (derivative p * p) = 1 := by
  rw [right,signRight_derivative_mul hp h,SignType.coe_one]

lemma left_deriv (hp : p ≠ 0) (h : p.eval x = 0) : left x (derivative p * p) = -1 := by
  have hh := right_deriv (x := -x) (mirror_ne hp) (by simpa using h)
  rw [derivative_comp,derivative_neg,derivative_X,neg_one_mul,neg_mul,right,signRight_neg,
    SignType.coe_neg,neg_eq_iff_eq_neg] at hh
  rw [left,mul_comp,right,hh]

lemma jump_deriv (hp : p ≠ 0) (h : p.eval x = 0) (g : ℝ[X]) (hg : g.eval x ≠ 0) :
    jump x (p*(derivative p*g)) = 2*sgn (g.eval x) := by
  rw [← mul_assoc,mul_comm p,jump,right_mul,left_mul,right_ne hg,left_ne hg,
    right_deriv hp h,left_deriv hp h]
  ring

end Sturm
end STLC3
