/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ExcRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hinge
open Times PrefixForm

variable {n : ℕ} {α : Type*} [Fintype α] [LinearOrder α]
    {A : Data (Fin n) (Times n)} {P : Pairs α (Fin n)} {t : Times n}

structure Standard (A : Data (Fin n) (Times n)) : Prop where
  start : A.start = 0
  slots : ∀ j, A.e j = unit j

lemma Standard.part (h : Standard A) (i j : Fin n) :
    A.part i j = if j ≤ i then A.speed j else 0 := by
  simp only [Data.part,h.start,zero_add,before,Finset.sum_apply,h.slots]
  rw [Finset.sum_eq_single j]
  · split <;> simp [unit_apply]
  · intro k _ hk
    split <;> simp [unit_apply,Ne.symm hk]
  simp

namespace Pairs

def localCoeff (P : Pairs α (Fin n)) (a : α) (k : Fin n) :=
  P.l a * unit (P.i a) k + P.h a * unit (P.j a) k

omit [Fintype α] in
lemma entry (h : Standard A) (P : Pairs α (Fin n)) (a : α) (k : Fin n) :
    P.vector A a k =
      P.σ a * (if k ≤ P.i a then A.speed k else 0) + P.localCoeff a k := by
  simp [vector,Data.variation,h.part,h.slots,localCoeff,add_assoc]

lemma active (h : Standard A) (ht : Active t A.speed)
    (ha : ∀ a, 0 < t (P.i a) ∧ 0 < t (P.j a))
    (x : EuclideanSpace ℝ α) : Active t (P.combine A x) := by
  intro k hk
  rw [combine_apply,Finset.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hi := unit_active (ha a).1 k hk
  have hj := unit_active (ha a).2 k hk
  simp [entry h,ht k hk,localCoeff,hi,hj]

/-- Each designated column is absent from every other local two-slot
term. No condition is placed on its appearance in the prefix terms. -/
structure Picks (P : Pairs α (Fin n)) (j : α ↪ Fin n) (r : ℝ) : Prop where
  hit : ∀ a, j a = P.i a ∨ j a = P.j a
  lower : ∀ a, r ≤ |P.localCoeff a (j a)|
  miss : ∀ a b, a ≠ b → P.localCoeff b (j a) = 0

def prefixSum (P : Pairs α (Fin n)) (x : EuclideanSpace ℝ α) (k : Fin n) :=
  ∑ b, if k ≤ P.i b then x b * P.σ b else 0

variable {j : α ↪ Fin n} {r R S : ℝ}

lemma Picks.entry (hp : P.Picks j r) (h : Standard A) (x : EuclideanSpace ℝ α) (a : α) :
    P.combine A x (j a) = P.prefixSum x (j a) * A.speed (j a) +
      x a * P.localCoeff a (j a) := by
  simp only [combine_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pairs.entry h,mul_add,
    Finset.sum_add_distrib,prefixSum,Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun b _ => by split <;> ring
  rw [Finset.sum_eq_single a]
  · intro b _ hb
    rw [hp.miss _ _ (Ne.symm hb),mul_zero]
  simp

lemma prefix_bound (hs : 0 ≤ R*S) (hσ : ∀ a, |P.σ a| ≤ R*S)
    (x : EuclideanSpace ℝ α) (k : Fin n) :
    |P.prefixSum x k| ≤ Fintype.card α * (R*S) * ‖x‖ := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _a : α, ‖x‖ * (R*S) := by
      refine Finset.sum_le_sum fun a _ => ?_
      split
      · rw [abs_mul,← Real.norm_eq_abs]
        exact mul_le_mul (PiLp.norm_apply_le _ _) (hσ a) (abs_nonneg _) (norm_nonneg _)
      rw [abs_zero]
      exact mul_nonneg (norm_nonneg _) hs
    _ = _ := by simp; ring

end Pairs
end Hinge
end STLC3
