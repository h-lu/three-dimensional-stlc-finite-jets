/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PatternDerivatives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

open Monom
variable {Ω : Set (Label m × Bool)} {d : Label m × Bool} {e : ℕ × ℕ} {S : Spot}

namespace Pattern
variable (P : Pattern C)


lemma y_index_v (i : Label m) :
    (P.index (i,false)).2 * P.B i = ((P.b:ℝ)-1) * P.B i := by
  by_cases he : P.B i = 0
  · simp [he]
  have hh := (V.coeff_v _ _ _ (P.main_ne he)).1
  simp only [index,View.shift_v,Prod.snd_sub,b,Nat.cast_sub hh,Nat.cast_one]

lemma horizontal (h : S.Basic) (ht : P.Leads S.x S.y) (hd : (i,true) ∈ P.roles)
    (hs : Entry (C := C) S (i,true)) :
    P.Scaled S (i,true) (C.G i) (P.A i) ∧
    P.Scaled S (i,true) (Monom.dx (C.G i)) (((P.a:ℝ)-1) * P.A i) ∧
    P.Scaled S (i,true) (Monom.dy (C.G i)) (P.b * P.A i) := by
  rw [← P.x_index_h]
  exact ⟨P.scaled h ht hd hs,P.first_derivatives h ht hd hs⟩

lemma vertical (h : S.Basic) (ht : P.Leads S.x S.y) (hd : (i,false) ∈ P.roles)
    (hs : Entry (C := C) S (i,false)) :
    P.Scaled S (i,false) (C.G i) (P.B i) ∧
    P.Scaled S (i,false) (Monom.dx (C.G i)) (((P.a:ℝ)+V.height i) * P.B i) ∧
    P.Scaled S (i,false) (Monom.dy (C.G i)) (((P.b:ℝ)-1) * P.B i) := by
  rw [← P.x_index_v,← P.y_index_v]
  exact ⟨P.scaled h ht hd hs,P.first_derivatives h ht hd hs⟩

end Pattern
end FastSector

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

open Monom

def survey {ι : Type} [Finite ι] (g : ι → Finset Power) : Finset Power :=
  (Set.finite_iUnion (fun i => (g i).finite_toSet)).toFinset

lemma survey_le {ι : Type} [Finite ι] (g : ι → Finset Power) (i : ι) : g i ⊆ survey g := by
  intro ν hn
  exact (Set.Finite.mem_toFinset _).mpr (mem_iUnion.mpr ⟨i,hn⟩)

def Fan.tracePowers (H : Fan F X) : Finset Power :=
  survey fun V : View H => survey fun C : Lens V =>
    (survey fun i => Monom.tests (support (C.G i))) ∪ (survey fun Ω => Monom.tests (C.joint Ω))

lemma Lens.trace_subset (C : Lens V) (i : Label m) : Monom.tests (support (C.G i)) ⊆ H.tracePowers :=
  by
    unfold Fan.tracePowers
    refine Finset.Subset.trans ?_ (survey_le _ V)
    refine Finset.Subset.trans ?_ (survey_le _ C)
    exact Finset.Subset.trans (survey_le (fun j => Monom.tests (support (C.G j))) i)
      Finset.subset_union_left

lemma Lens.joint_subset (C : Lens V) (Ω : Set (Label m × Bool)) :
    Monom.tests (C.joint Ω) ⊆ H.tracePowers :=
  by
    unfold Fan.tracePowers
    refine Finset.Subset.trans ?_ (survey_le _ V)
    refine Finset.Subset.trans ?_ (survey_le _ C)
    exact Finset.Subset.trans (survey_le (fun Γ => Monom.tests (C.joint Γ)) Ω)
      Finset.subset_union_right

end FastSector

end STLC3
