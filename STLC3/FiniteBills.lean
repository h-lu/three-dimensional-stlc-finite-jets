/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VerticalDebit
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
variable {ι : Type} {M : Value tiny}

lemma sum_dominated (S : Finset ι) (p : ι → ℝ → ℝ) (h : ∀ j ∈ S, along tiny (p j) ≲ₐ M) :
    along tiny (fun s => ∑ j ∈ S, p j s) ≲ₐ M := by
  classical
  induction S using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact no_size _
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Scale
namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}


open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

open Hinge Param PrefixForm
variable {M : Value tiny}

lemma speed_size (f : Family B D F i X univ K) (j : Fin n) :
    along tiny (fun s => f.speed s j) ≲ₐ f.span j := by
  obtain ⟨c,_,hc⟩ := f.speed_bound
  refine Slot.limited (C := c) ?_
  filter_upwards [hc.filter_mono tiny_le] with s hs
  rw [abs_of_nonneg (hs j).2.2.1,abs_of_nonneg (hs j).1]
  exact (hs j).2.2.2

lemma bill_of_terms (h : ∀ y, y ≤ j → f.Live y → f.slotCharge y*f.span y ≲ₐ M) :
    f.bill j ≲ₐ M := by
  apply sum_dominated Finset.univ (fun y s => if y ≤ j then f.toll s y*f.speed s y else 0)
  intro y _
  by_cases he : y ≤ j
  · simp only [ite_eq_left he,along_mul]
    apply ((f.speed_size y).mul_left (f.slotCharge y)).trans
    by_cases hy : f.Live y
    · exact h _ he hy
    rw [span_dead hy,mul_zero]
    exact no_size _
  simp only [ite_eq_right he]
  exact no_size _

end Hierarchy.Family

end STLC3
