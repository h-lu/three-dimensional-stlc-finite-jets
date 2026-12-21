/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PivotTests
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


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

variable {e : FastLabel F X}

open Monom
variable {Q : Pattern (C.pivot e)} {Ξ : Finset Power}

def pivotTests (P : Pattern C) (e : FastLabel F X) (Q : Pattern (C.pivot e)) : Finset Power :=
  let M := (front_finite (support (ground (C.cz e)))).toFinset
  ((tests (support fun p => ground (C.cy e) p - p.2) ∪ tests (support (ground (C.cz e)))) ∪
    tests {P.key+((V.pivot e).cap,0),Q.key+(V.cap,0)}) ∪
  M.biUnion fun u => tests {P.key,(V.cap,u.2)} ∪ tests {Q.key,((V.pivot e).cap,u.2)}

def Fan.pivotPowers (H : Fan F X) :=
  survey fun V : View H => survey fun C : Lens V => survey fun P : Pattern C =>
    survey fun e => survey fun Q => pivotTests P e Q

lemma pivot_subset (P : Pattern C) (e : FastLabel F X) (Q : Pattern (C.pivot e)) :
    pivotTests P e Q ⊆ H.pivotPowers := by
  unfold Fan.pivotPowers
  refine Finset.Subset.trans ?_ (survey_le _ V)
  refine Finset.Subset.trans ?_ (survey_le _ C)
  refine Finset.Subset.trans ?_ (survey_le _ P)
  refine Finset.Subset.trans ?_ (survey_le _ e)
  exact survey_le _ Q

lemma pivot_parts (ht : H.pivotPowers ⊆ Ξ) (P : Pattern C) (e : FastLabel F X)
    (Q : Pattern (C.pivot e)) :
    (tests (support fun p => ground (C.cy e) p - p.2) ⊆ Ξ ∧
    tests (support (ground (C.cz e))) ⊆ Ξ) ∧
    tests {P.key+((V.pivot e).cap,0),Q.key+(V.cap,0)} ⊆ Ξ ∧
    ∀ k, (0,k) ∈ front (support (ground (C.cz e))) →
      tests {P.key,(V.cap,k)} ⊆ Ξ ∧ tests {Q.key,((V.pivot e).cap,k)} ⊆ Ξ := by
  have he := (pivot_subset P e Q).trans ht
  unfold pivotTests at he
  simp only [Finset.union_subset_iff] at he
  refine ⟨he.1.1,he.1.2,fun k hk => ?_⟩
  have hu := Finite.mem_toFinset (front_finite (support (ground (C.cz e)))) |>.mpr hk
  rw [← Finset.union_subset_iff]
  exact fun _ hh => he.2 (Finset.mem_biUnion.mpr ⟨_,hu,hh⟩)

lemma Spot.Pivot.matched (h : S.Pivot P e)
    (hh : Q.roles = P.roles) (hn : (S.slide C e).Report Q)
    (hd : S.Distinct Ξ) (ht : H.pivotPowers ⊆ Ξ) : S.Matched P e Q := by
  obtain ⟨_,ha,hb⟩ := pivot_parts ht P e Q
  refine ⟨h,hh,hn,fun k hk => hd.only_y h.toBasic (hb k hk).1,?_,
    hd.parallel h.toBasic h.x_size h.y_size ha⟩
  intro k hk hu
  exact (hd.shift h.x_size h.y_size).only_y h.plane (hb k hk).2
    (hu.trans (h.y_size.pow _).symm)

end FastSector

end STLC3
