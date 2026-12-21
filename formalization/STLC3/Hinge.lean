/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UpperForm
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hinge
open PrefixForm

variable {ι V : Type*} [Fintype ι] [LinearOrder ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- First and second differentials of a word, with a possible initial
variation. The rows ξ only need to agree on earlier columns. -/
structure Data (ι V : Type*) [LinearOrder ι] [NormedAddCommGroup V] [NormedSpace ℝ V] where
  D : V →L[ℝ] State
  H : V →L[ℝ] V →L[ℝ] ℝ
  start : V
  e : ι → V
  ξ : ι → Axis
  speed : ι → ℝ
  symm : ∀ v w, H v w = H w v
  initial : ∀ j, H start (e j) = ξ j (D start)
  triangle : ∀ i j, i ≤ j → H (e i) (e j) = ξ j (D (e i))

namespace Data
variable (A : Data ι V) {i j r : ι}

def part (i : ι) := A.start + before (fun r => A.speed r • A.e r) i
def whole := A.start + ∑ r, A.speed r • A.e r

def changeRow (i : ι) : Axis := A.speed i • A.ξ i

def cross (i j : ι) := A.ξ j (A.D (A.e i)) - A.ξ i (A.D (A.e j))

def variation (i j : ι) (σ l h : ℝ) :=
  σ • A.part i + l • A.e i + h • A.e j

def between (i j : ι) :=
  ∑ r, if i < r then A.speed r * (if r < j then A.cross r j else 0) else 0

lemma part_add (i : ι) :
    A.part i + after (fun r => A.speed r • A.e r) i = A.whole := by
  rw [part,add_assoc,total_cut,whole]

lemma early (hir : i ≤ r) : A.H (A.part i) (A.e r) = A.ξ r (A.D (A.part i)) := by
  simp only [part,before,map_add,map_sum,add_apply,sum_apply,A.initial]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  split
  · next hk => rw [map_smul,smul_apply,map_smul,map_smul,A.triangle k r (hk.trans hir)]
  simp

omit [Fintype ι] in
lemma late (r j : ι) : A.H (A.e j) (A.e r) = A.ξ r (A.D (A.e j)) +
    if r < j then A.cross r j else 0 := by
  split
  · next h =>
    rw [A.symm,A.triangle _ _ h.le,cross]
    ring
  · next h => rw [A.triangle _ _ (le_of_not_gt h),add_zero]

theorem commute (hir : i ≤ r) (j : ι) (σ l h : ℝ) :
    A.H (A.variation i j σ l h) (A.e r) =
      A.ξ r (A.D (A.variation i j σ l h)) + h * (if r < j then A.cross r j else 0) := by
  simp only [variation,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,
    A.early hir,A.triangle i r hir,A.late r j]
  ring

theorem tail (hir : i ≤ r) (j : ι) (σ l h : ℝ) :
    A.H (A.variation i j σ l h) A.whole =
      A.H (A.variation i j σ l h) (A.part r) +
      (after A.changeRow r) (A.D (A.variation i j σ l h)) + h * A.between r j := by
  rw [← A.part_add r,map_add,add_assoc,between,after,after,map_sum,sum_apply,
    Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split
  · next hk =>
    rw [map_smul,smul_eq_mul,A.commute (hir.trans hk.le),changeRow,smul_apply,smul_eq_mul]
    ring
  · simp

lemma adjacent (i j : ι) (h : ∀ r, i < r → j ≤ r) : A.between i j = 0 := by
  apply Finset.sum_eq_zero
  intro r _
  split
  · next hr => rw [ite_eq_right (not_lt.mpr (h _ hr)),mul_zero]
  · rfl

end Data
end Hinge
end STLC3
