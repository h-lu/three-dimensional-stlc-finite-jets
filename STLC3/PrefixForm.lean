/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProjectionBound
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


/-! The contribution quadratic in the prefix coefficients of §13.
We expand from the last cut. Each correction is a square on a
half-open interval, allowing positions of zero duration. -/

namespace PrefixForm

variable {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]

def eval (M : α → α → ℝ) (x : α → ℝ) :=
  ∑ i, ∑ j, x i * x j * M i j

def dot (u x : α → ℝ) := ∑ i, u i * x i

def outer (c : ℝ) (u : α → ℝ) (i j : α) := c * u i * u j

lemma eval_outer (c : ℝ) (u x : α → ℝ) :
    eval (outer c u) x = c * (dot u x)^2 := by
  simp only [eval,outer,dot,sq,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma eval_sum (M : β → α → α → ℝ) (x : α → ℝ) :
    eval (fun i j => ∑ b, M b i j) x = ∑ b, eval (M b) x := by
  simp only [eval,Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset β)) (t := (Finset.univ : Finset α))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma eval_sub (M N : α → α → ℝ) (x : α → ℝ) :
    eval (fun i j => M i j - N i j) x = eval M x - eval N x := by
  simp only [eval,mul_sub,Finset.sum_sub_distrib]

lemma dot_sub (u v x : α → ℝ) : dot (u-v) x = dot u x - dot v x := by
  simp only [dot,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

variable [LinearOrder ι]

def tail (p : α → ι) (a : ι) (j : α) : ℝ := if a ≤ p j then 1 else 0

def before {E : Type*} [AddCommMonoid E] (f : ι → E) (r : ι) :=
  ∑ a, if a ≤ r then f a else 0

def after {E : Type*} [AddCommMonoid E] (f : ι → E) (r : ι) :=
  ∑ a, if r < a then f a else 0

omit [Fintype ι] [Fintype α] in
lemma tail_square (p : α → ι) (a : ι) (c : ℝ) (i j : α) :
    outer c (tail p a) i j = if a ≤ min (p i) (p j) then c else 0 := by
  simp only [outer,tail,le_min_iff]
  split_ifs <;> simp_all

omit [Fintype ι] [Fintype α] in
lemma interval_square (p : α → ι) (a b : ι) (c : ℝ) (i j : α) :
    outer (if a < b then c else 0) (tail p a - tail p b) i j =
      if a ≤ min (p i) (p j) then (if max (p i) (p j) < b then c else 0) else 0 := by
  simp only [outer,Pi.sub_apply,tail,le_min_iff,max_lt_iff]
  by_cases h : a < b
  · rw [ite_eq_left h]
    by_cases hi : b ≤ p i
    · simp [hi,h.le.trans hi,not_lt.mpr hi]
    by_cases hj : b ≤ p j
    · simp [hj,h.le.trans hj,not_lt.mpr hj]
    simp only [hi,hj,ite_false,sub_zero,lt_of_not_ge hi,lt_of_not_ge hj,and_self,ite_true]
    split_ifs <;> simp_all
  rw [ite_eq_right h,zero_mul,zero_mul]
  split_ifs with h₁ h₂
  · exact (h (h₁.1.trans_lt h₂.1)).elim
  all_goals rfl

end PrefixForm
end STLC3
