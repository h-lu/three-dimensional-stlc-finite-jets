/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Hinge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hinge
open PrefixForm
variable {ι V α : Type*} [Fintype ι] [LinearOrder ι] [LinearOrder α]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Pairs (α ι : Type*) [LinearOrder α] [LinearOrder ι] where
  i : α → ι
  j : α → ι
  σ : α → ℝ
  l : α → ℝ
  h : α → ℝ
  lt : ∀ a, i a < j a
  ordered : ∀ a b, a < b → j a ≤ i b

namespace Pairs
variable (P : Pairs α ι) (A : Data ι V)

omit [Fintype ι] in
lemma mono : StrictMono P.i := fun a b h => (P.lt a).trans_le (P.ordered a b h)

def vector (a : α) := A.variation (P.i a) (P.j a) (P.σ a) (P.l a) (P.h a)

def diag (a : α) :=
  P.l a * P.h a * A.cross (P.i a) (P.j a) -
    P.σ a * (P.h a * A.between (P.i a) (P.j a))

def row (a : α) : Axis := P.l a • A.ξ (P.i a) + P.h a • A.ξ (P.j a)

def cost (l : ι → ℝ) (a : α) := l (P.i a) * P.l a + l (P.j a) * P.h a

def prior (l : ι → ℝ) (a : α) :=
  P.σ a * before (fun r => l r * A.speed r) (P.i a) + P.cost l a

def mixed (a b : α) := A.H (P.vector A a) (P.vector A b)

lemma mixed_expand {a b : α} (hab : a ≤ b) :
    P.mixed A a b = (if a = b then P.diag A a else 0) +
      P.σ b * (A.H (P.vector A a) A.whole -
        after A.changeRow (P.i b) (A.D (P.vector A a))) +
      P.row A b (A.D (P.vector A a)) := by
  have he := P.mono.monotone hab
  have h₁ := A.tail he (P.j a) (P.σ a) (P.l a) (P.h a)
  have h₂ := A.commute he (P.j a) (P.σ a) (P.l a) (P.h a)
  have h₃ := A.commute (he.trans (P.lt b).le) (P.j a) (P.σ a) (P.l a) (P.h a)
  have hj : P.j b < P.j a → False := by
    rcases hab.eq_or_lt with h|h
    · subst b; exact lt_irrefl _
    exact not_lt.mpr ((P.ordered _ _ h).trans (P.lt _).le)
  rw [ite_eq_right hj,mul_zero,add_zero] at h₃
  have h₄ : P.mixed A a b = P.σ b * A.H (P.vector A a) (A.part (P.i b)) +
      P.l b * A.H (P.vector A a) (A.e (P.i b)) +
      P.h b * A.H (P.vector A a) (A.e (P.j b)) := by
    simp only [mixed,vector,Data.variation,map_add,map_smul,smul_eq_mul]
  rw [h₄,row,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,vector,h₁,h₂,h₃]
  rcases hab.eq_or_lt with h|h
  · subst b
    rw [ite_eq_left (P.lt _),ite_eq_left rfl,diag]
    ring
  · have hbetween := A.adjacent (P.i b) (P.j a)
      (fun r hr => (P.ordered _ _ h).trans hr.le)
    rw [ite_eq_right (not_lt.mpr (P.ordered _ _ h)),ite_eq_right h.ne,hbetween]
    ring

/-- The ordered-pair Hessian, with both duration and initial-state
directions retained. W is the derivative of the terminal covector. -/
theorem formula (l dl : ι → ℝ) (k : ι → State) (W : Axis)
    (hD : ∀ a, A.D (P.vector A a) = -(P.prior A l a) • k (P.i a))
    (hH : ∀ a, A.H (P.vector A a) A.whole =
      -P.prior A dl a - W (A.D (P.vector A a))) :
    Formula (P.mixed A) P.i (P.diag A) P.σ (P.cost l) (P.cost dl)
      (before fun i => l i * A.speed i) (before fun i => dl i * A.speed i)
      (fun i => -W - after A.changeRow i) k (P.row A) := by
  intro a b hab
  rw [P.mixed_expand A hab,hH,hD]
  simp only [sub_apply,neg_apply,map_smul,smul_eq_mul,prior]
  ring

end Pairs
end Hinge
end STLC3
