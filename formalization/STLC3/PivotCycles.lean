/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PivotZone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

namespace Node
variable {h : f.Node a I} {V : View H} {C : Lens V} {ν : Power}
variable {w : PlaneWeight} {ρ : ℝ} {t A₀ L : ℕ} {p : Fin B} {d : Label m}
open Taylor Transport.FlowWord
open MonotoneChart PlaneWeight
variable {j' y : Fin n}
variable {Ξ : Finset Power} 

open FastSector.Monom
variable {P : FastSector.Pattern C} {Ω : Set (Label m × Bool)} {Q : ℝ → State}

variable {c e o w₀ : ℕ} {τ : Bool}


variable {d₀ : FastLabel F X} {S : Spot} {V' : View H} {C' : Lens V'}
    {P' : FastSector.Pattern (C.pivot d₀)} {σ : ℝ}

def Aligned (h : f.Node a I) (P : FastSector.Pattern C) (g : Fin B) (l r : ℕ) :=
  ∀ e : FastLabel F X, (e.val,true) ∈ P.roles →
    ∃ P' : FastSector.Pattern (C.pivot e), h.Alignment P g e P' ∧ h.Clear P' g l r

lemma Aligned.shrink (U : h.Aligned P g l r) (hl : l ≤ c) (hr : e ≤ r) :
    h.Aligned P g c e := by
  intro d hd
  obtain ⟨P',hp,hc⟩ := U d hd
  exact ⟨P',hp,hc.shrink hl hr⟩

theorem Tested.aligned (U : h.Tested V Ξ l r)
    (Z : h.Zone P c o) (hl : l ≤ c) (hr : o ≤ r) (ha : P.Quiet) (hn : C.ε < 0)
    (A : f.Scene b α μ R k) (hc : f.Common) (hg : c < g.val) (ho : g.val < o)
    (hb : w₀ ≤ B) (hs : t + spaced (Nat.card (FastLabel F X)*20) N ≤ w₀) :
    ∃ u, t ≤ u ∧ u+N ≤ w₀ ∧ h.Aligned P g u (u+N) := by
  classical
  let D := {d : FastLabel F X // (d.val,true) ∈ P.roles}
  let _ : Fintype D := Fintype.ofFinite _
  choose P₁ hp using fun d : D => U.align Z hl hr ha hn A hc hg ho (d₀ := d.val) d.property
  let T : D → Finset (Fin n) := fun d => Finset.univ.filter fun j => h.LightAt (P₁ d) g j
  have he (d : D) (j : Fin n) : j ∈ T d ↔ h.LightAt (P₁ d) g j := by simp [T]
  have ht (d : D) (_ : d ∈ Finset.univ) : (T d).card ≤ 20 :=
    (hp d).zone.light_bound A le_rfl (Nat.lt_succ_self _) (T d) fun j => (he d j).mp
  have hd : (Finset.univ : Finset D).card ≤ Nat.card (FastLabel F X) := by
    rw [Finset.card_univ,← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective (fun d : D => d.val) Subtype.val_injective
  have hu := (Finset.card_biUnion_le_card_mul Finset.univ T 20 ht).trans (Nat.mul_le_mul_right _ hd)
  obtain ⟨u,ht,hw,hh⟩ := Cell.avoid h g _ hu N hs
  refine ⟨u,ht,hw,?_⟩
  intro e he'
  let d : D := ⟨e,he'⟩
  exact ⟨P₁ d,hp d,(hp d).zone,hw.trans hb,fun j hj hv =>
    hh j hj (Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ _,(he d j).mpr hv⟩)⟩

end Node
end Hierarchy.Family

end STLC3
