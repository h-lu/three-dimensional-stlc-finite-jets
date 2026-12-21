/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FrozenGradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Times

variable {n : ℕ} {ι : Type*} [Fintype ι]

def select (j : ι ↪ Fin n) : Times n →L[ℝ] EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (j i)))

omit [Fintype ι] in
@[simp] lemma select_apply (j : ι ↪ Fin n) (t : Times n) (k : ι) :
    select j t k = t (j k) := rfl

/-- The other coordinates stay fixed. The effective scale after
multiplication by the base price l is l*r. -/
def adjust (j : ι ↪ Fin n) (ρ : Times n) (r : ℝ) (y : EuclideanSpace ℝ ι) : Times n :=
  fun k => ρ k + r * ∑ i, if k = j i then y i else 0

@[simp] lemma adjust_zero (j : ι ↪ Fin n) (ρ : Times n) (r : ℝ) : adjust j ρ r 0 = ρ := by
  funext k
  simp [adjust]

lemma adjust_selected (j : ι ↪ Fin n) (ρ : Times n) (r : ℝ) (y : EuclideanSpace ℝ ι)
    (k : ι) : adjust j ρ r y (j k) = ρ (j k) + r*y k := by
  classical
  simp [adjust,EmbeddingLike.apply_eq_iff_eq]

lemma adjust_other (j : ι ↪ Fin n) (ρ : Times n) (r : ℝ) (y : EuclideanSpace ℝ ι)
    {k : Fin n} (hk : k ∉ range j) : adjust j ρ r y k = ρ k := by
  have hn (i : ι) : k ≠ j i := fun he => hk ⟨i,he.symm⟩
  simp [adjust,hn]

theorem adjust_charge (j : ι ↪ Fin n) (ρ : Times n) (r : ℝ) (y : EuclideanSpace ℝ ι)
    (v : Times n) :
    charge (adjust j ρ r y) v = charge ρ v + r * inner ℝ y (select j v) := by
  classical
  simp only [charge,adjust,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  congr 2
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm,PiLp.inner_apply]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp [RCLike.inner_apply,mul_comm]

lemma select_bound (j : ι ↪ Fin n) (v : Times n) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, |v (j i)| ≤ C) :
    ‖select j v‖ ≤ Real.sqrt (Fintype.card ι) * C := by
  rw [EuclideanSpace.norm_eq,← Real.sqrt_sq hC,← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _i : ι, C^2 := Finset.sum_le_sum (fun i _ => by
      rw [select_apply,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i) _)
    _ = _ := by simp

end Times
end STLC3
