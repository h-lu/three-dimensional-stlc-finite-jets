/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PrefixPSD
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace PrefixForm
variable {ι E : Type*} [Fintype ι] [LinearOrder ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E]

def earlier (b : ι → ℝ) (i : ι) := ∑ j, if j < i then b j else 0

/-- A difference of a product of two prefix sums. -/
def jump (b : ι → ℝ) (k dk : ι → E) (i : ι) :=
  b i • k i + earlier b i • dk i

omit [NormedSpace ℝ E] in
lemma total_cut (z : ι → E) (i : ι) : before z i + after z i = ∑ j, z j := by
  rw [before,after,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rcases le_or_gt j i with h|h
    · simp [h,not_lt.mpr h]
    · simp [h,not_le.mpr h]

omit [NormedSpace ℝ E] in
lemma interval_sum {k dk : ι → E} {k₀ : E} (he : ∀ i, k i = k₀ + before dk i)
    {a b : ι} (hab : a ≤ b) :
    k a + (∑ j, if j ≤ b then (if a < j then dk j else 0) else 0) = k b := by
  rw [he a,he b,add_assoc,before,before,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rcases le_or_gt i a with h|h
  · simp [h,not_lt.mpr h,h.trans hab]
  simp [h,not_le.mpr h]

theorem before_jump {k dk : ι → E} {k₀ : E} (he : ∀ i, k i = k₀ + before dk i)
    (b : ι → ℝ) (i : ι) : before (jump b k dk) i = before b i • k i := by
  let H := fun r j => if j ≤ i then (if r < j then b r • dk j else 0) else 0
  have h₁ (j : ι) : (if j ≤ i then jump b k dk j else 0) =
      (if j ≤ i then b j • k j else 0) + ∑ r, H r j := by
    by_cases h : j ≤ i
    · simp only [h,ite_true,H,jump,earlier,Finset.sum_smul,ite_smul,zero_smul]
    simp [H,h]
  rw [before,before,Finset.sum_smul]
  simp only [h₁,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j r => H r j),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : r ≤ i
  · simp only [h,ite_true]
    have hh := congrArg (fun x => b r • x) (interval_sum he h)
    simpa only [H,smul_add,Finset.smul_sum,smul_ite,smul_zero] using hh
  have hz (j : ι) : H r j = 0 := by
    by_cases hj : j ≤ i
    · simp [H,hj,show ¬r < j from fun hh => h (hh.le.trans hj)]
    simp [H,hj]
  simp [h,hz]

end PrefixForm
end STLC3
