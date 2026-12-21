/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NodeLoaded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Positions IntervalChain
variable {B D n m a : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {t : ℕ}


/-- Proposition on groups consisting only of slow letters. Once the system
and the size of the original alphabet are fixed, every stopped node has
a fast letter for all sufficiently large branching numbers. -/
theorem fast_letter (X : System m) (D : ℕ) :
    ∀ᶠ B : ℕ in atTop, ∀ {n : ℕ} {F : Frame} {i : Fin n → Label m} {K : ℝ}
      {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
      {f : Family B D F i X univ K} {a : ℕ} {I : List (Label m)},
      f.Scene b α μ R k → f.Common → f.Node a I → ∃ l ∈ I, X.vertex l 0 ≠ 0 := by
  obtain ⟨d,hd⟩ := X.cutoff
  choose M _ hM using fun p : Fin (D+1) => slow_criterion p.val d
  obtain ⟨L,hL⟩ := Finite.bddAbove_range M
  filter_upwards [eventually_ge_atTop L] with B hB
  intro n F i K b α μ R k f a I A hc h
  by_contra! hs
  have := Fin.nontrivial_iff_two_le.mpr h.size
  let p : Fin (D+1) := ⟨I.length,Nat.lt_succ_of_le h.size_bound⟩
  let g : Fin B := ⟨0,A.groups⟩
  have hb : M p ≤ B := (hL (mem_range_self p)).trans hB
  exact hM p (h.group g) (Fintype.card_fin _) hd A hc (fun x => hs _ (List.get_mem I x))
    ((h.loaded g).portion hb)

end Hierarchy.Family
end STLC3
