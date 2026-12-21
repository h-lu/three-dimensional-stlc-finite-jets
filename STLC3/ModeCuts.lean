/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ClearRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open MonotoneChart Transport Transport.Sheet PlaneWeight
variable {ν m d x y u r : ℝ} {q p : Space} {t : ℕ}

namespace Mode
open Polynomial
variable (A B E : Mode)
variable {s : Set ℝ} {P : Polynomial ℝ} {ι : Type} {M : ι → Mode} {a b c : ι}

def testPoly (ν m : ℝ) : Fin 6 → Polynomial ℝ
  | 0 => A.speed ν
  | 1 => A.G
  | 2 => A.gap B ν
  | 3 => A.force B ν m
  | 4 => A.triple B E ν
  | 5 => A.resonance ν m

lemma test_degree {n : ℕ} (ha : A.G.natDegree ≤ n) (hb : B.G.natDegree ≤ n)
    (he : E.G.natDegree ≤ n) (ν m : ℝ) (j : Fin 6) :
    (A.testPoly B E ν m j).natDegree ≤ n+1 := by
  fin_cases j
  · exact (A.speed_degree ν).trans (Nat.succ_le_succ (Nat.zero_le n))
  · exact ha.trans (Nat.le_succ _)
  · exact gap_degree ha hb ν
  · exact (force_degree ha hb ν m).trans (Nat.le_succ _)
  · exact triple_degree ha hb he ν
  · exact resonance_degree ha ν m

variable [Fintype ι]

abbrev cutBound (ι : Type) [Fintype ι] (n : ℕ) :=
  Fintype.card (ι × ι × ι × Fin 6) * (n+1)

def cuts (M : ι → Mode) (ν m : ℝ) :=
  Finset.univ.biUnion fun e : ι × ι × ι × Fin 6 =>
    points ((M e.1).testPoly (M e.2.1) (M e.2.2.1) ν m e.2.2.2)

lemma cuts_bound {n : ℕ} (h : ∀ a, (M a).G.natDegree ≤ n) (ν m : ℝ) :
    (cuts M ν m).card ≤ cutBound ι n :=
  Finset.card_biUnion_le_card_mul _ _ _ fun e _ =>
    (points_bound _).trans (test_degree _ _ _ (h e.1) (h e.2.1) (h e.2.2.1) _ _ _)

lemma regular_of_avoid (hν : 0 < ν) (hs : s.OrdConnected)
    (h : ∀ u ∈ s, u ∉ cuts M ν m) : Regular M ν m s := by
  have all (a b c : ι) (j : Fin 6) :
      Clear s ((M a).testPoly (M b) (M c) ν m j) := by
    refine clear_of_avoid hs fun x hx hp => h x hx ?_
    exact Finset.mem_biUnion.mpr ⟨(a,b,c,j),Finset.mem_univ _,hp⟩
  exact ⟨hν,fun a => all a a a 0,fun a => all a a a 1,fun a b => all a b a 2,
    fun a b => all a b a 3,fun a b c => all a b c 4,fun a => all a a a 5⟩

end Mode
end FastSector

end STLC3
