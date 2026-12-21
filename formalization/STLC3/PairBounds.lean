/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PairCharges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hinge.Pairs
open PrefixForm

variable {ι V α : Type*} [Fintype ι] [LinearOrder ι] [LinearOrder α]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : Data ι V} {P : Pairs α ι} {l dl : ι → ℝ}
    {K S M : ℝ} {W : Axis}

/-- M bounds the two costs, including the absolute values of their
respective coefficients. S can grow without bound. -/
structure Coefficients (P : Pairs α ι) (l : ι → ℝ) (K S M : ℝ) : Prop where
  big : 1 ≤ S
  pos : 0 ≤ M
  magnitude : ∀ a, |P.l a| + |P.h a| ≤ K
  coeff : ∀ a, |P.σ a| ≤ K*S
  max : ∀ a, l (P.i a) * |P.l a| + l (P.j a) * |P.h a| ≤ M

omit [Fintype ι] in
lemma Coefficients.cost (h : P.Coefficients l K S M) (hl : ∀ i, 0 ≤ l i) (a : α) :
    |P.cost l a| ≤ M := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (hl _),abs_of_nonneg (hl _)]
  exact h.max a

omit [Fintype ι] in
lemma Coefficients.derivative (h : P.Coefficients l K S M)
    (hK : 0 ≤ K) (hd : ∀ i, |dl i| ≤ K*l i) (a : α) :
    |P.cost dl a| ≤ K*M := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right (hd _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (hd _) (abs_nonneg _))).trans ?_
  rw [mul_assoc,mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (h.max a) hK

omit [Fintype ι] in
lemma Coefficients.row_estimate (h : P.Coefficients l K S M) (hK : 0 ≤ K)
    (hl : ∀ i, 0 ≤ l i) (hm : Monotone l) (hξ : ∀ i, ‖A.ξ i‖ ≤ K) (a : α) :
    ‖P.row A a‖ ≤ K^2 ∧ l (P.i a) * ‖P.row A a‖ ≤ K*M := by
  have hu : ‖P.row A a‖ ≤ (|P.l a| + |P.h a|) * K := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hξ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hξ _) (abs_nonneg _))
  refine ⟨hu.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right (h.magnitude a) hK),
    (mul_le_mul_of_nonneg_left hu (hl _)).trans ?_⟩
  rw [← mul_assoc,mul_comm _ K,mul_add]
  apply mul_le_mul_of_nonneg_left _ hK
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hm (P.lt a).le)
    (abs_nonneg _))).trans (h.max a)

lemma after_estimate (hξ : ∀ i, ‖A.ξ i‖ ≤ K) (hk : 0 ≤ K)
    (ht : ∀ i, 0 ≤ A.speed i) (hs : ∑ i, A.speed i ≤ 1/2) (hw : ‖W‖ ≤ K/2) (i : ι) :
    ‖-W - after A.changeRow i‖ ≤ K := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  have hu : ‖after A.changeRow i‖ ≤ K*(∑ i, A.speed i) := by
    apply (norm_sum_le _ _).trans
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    split
    · rw [Data.changeRow,norm_smul,Real.norm_eq_abs,abs_of_nonneg (ht _),mul_comm]
      exact mul_le_mul_of_nonneg_right (hξ _) (ht _)
    rw [norm_zero]
    exact mul_nonneg hk (ht _)
  linarith [mul_le_mul_of_nonneg_left hs hk]

end Hinge.Pairs
end STLC3
