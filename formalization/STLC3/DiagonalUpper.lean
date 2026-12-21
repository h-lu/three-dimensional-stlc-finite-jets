/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PrefixBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace PrefixForm
variable {ι α : Type*} [Fintype α] [LinearOrder α] [LinearOrder ι]
    {M : ι → ι → ℝ} {H : α → α → ℝ} {D σ : α → ℝ} {p : α → ι} {c : ℝ}

omit [LinearOrder α] in
lemma eval_bound (h : ∀ i j, |H i j| ≤ c) (x : α → ℝ) :
    eval H x ≤ (Fintype.card α : ℝ) * c * ∑ i, (x i)^2 := by
  have hh (i j) : x i * x j * H i j ≤ c/2 * ((x i)^2 + (x j)^2) := by
    have hp := (abs_nonneg _).trans (h i j)
    have h₁ := mul_le_mul_of_nonneg_left (h i j) (abs_nonneg (x i*x j))
    have h₂ := mul_le_mul_of_nonneg_right
      (show |x i*x j| ≤ ((x i)^2 + (x j)^2)/2 from abs_le.mpr
        ⟨by nlinarith [sq_nonneg (x i + x j)],by nlinarith [sq_nonneg (x i - x j)]⟩) hp
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact h₁.trans (h₂.trans_eq (by ring))
  refine le_trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum fun j _ => hh i j)) ?_
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul]
  exact le_of_eq (by ring)

omit [Fintype α] [LinearOrder ι] in
lemma symm_bound (hh : ∀ i j, H i j = H j i) (hb : ∀ i j, i ≤ j → |H i j| ≤ c) :
    ∀ i j, |H i j| ≤ c := by
  intro i j
  rcases le_total i j with he|he
  · exact hb i j he
  rw [hh]
  exact hb _ _ he

omit [LinearOrder ι] in
/-- The term involving two prefix coefficients has a favorable sign.
Only the residual after removing that term is estimated entry by entry. -/
theorem diagonal_upper (hm : ∀ i j, M i j = M j i)
    (hp : ∀ x, 0 ≤ eval (fun i j => M (p i) (p j)) x)
    (hh : ∀ i j, H i j = H j i)
    (he : ∀ i j, i ≤ j → |H i j - (if i = j then D i else 0) +
      σ i * σ j * M (p i) (p j)| ≤ c)
    (x : α → ℝ) :
    eval H x ≤ (∑ i, (x i)^2 * D i) +
      (Fintype.card α : ℝ) * c * (∑ i, (x i)^2) := by
  let R := fun i j => H i j - (if i = j then D i else 0) + σ i * σ j * M (p i) (p j)
  have hr : ∀ i j, R i j = R j i := by
    intro i j
    by_cases hij : i = j
    · subst j; rfl
    simp only [R,hij,Ne.symm hij,ite_false,hh i j,hm (p i) (p j),mul_comm (σ i)]
  have h₁ := eval_bound (symm_bound hr he) x
  have hi : eval R x = eval H x - (∑ i, (x i)^2 * D i) +
      eval (fun i j => M (p i) (p j)) (fun i => x i * σ i) := by
    have hd (i) : x i ^ 2 * D i =
        ∑ j, x i*x j*(if i = j then D i else 0) := by simp [sq]
    simp only [eval,hd,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold R
    ring
  linarith [hp (fun i => x i * σ i)]

end PrefixForm
end STLC3
