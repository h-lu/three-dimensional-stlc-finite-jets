/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PivotInequality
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


variable {x z j₀ j₁ : Fin n} {M T N₀ : Value tiny} {σ : ℝ}

variable {d₀ : FastLabel F X} {P' : FastSector.Pattern (C.pivot d₀)}
    {Δ : Finset ℝ}
namespace Alignment
variable (U : h.Alignment P g d₀ P')
include U


lemma split (hS : h.Split P g) : h.Split P' g := by
  intro d hd
  rw [U.roles] at hd
  rcases hS d hd with h|h
  · exact Or.inl fun _ hj _ hρ =>
      (U.mapped _ hj _ hρ).new_split hd (h _ hj _ hρ)
  exact Or.inr fun _ hj _ hρ => (U.mapped _ hj _ hρ).new_costly hd (h _ hj _ hρ)

lemma table (hS : h.OffTable C g Δ) : h.OffTable (C.pivot d₀) g Δ := by
  intro j hj ρ hρ d hd
  rw [Spot.ordX_eq (U.mapped _ hj _ hρ).size_x]
  exact hS j hj ρ hρ d hd

lemma grid (hb : r ≤ B) (hS : h.Grid C g l r L) : h.Grid (C.pivot d₀) g l r L := by
  intro j j' hj hj' he ρ hρ σ hσ
  rw [Spot.ordX_eq (U.mapped _ (hj.present hb) _ hρ).size_x,
    Spot.ordX_eq (U.mapped _ (hj'.present hb) _ hσ).size_x]
  exact hS j j' hj hj' he ρ hρ σ hσ

lemma costly (hb : r ≤ B) (hS : h.Costly P g l r) : h.Costly P' g l r := by
  intro j hj hg hh
  have hs := U.mapped _ (hj.present hb) 1 (right_mem_Icc.mpr zero_le_one)
  have he := hs.size_x.1.mul_left (h.groupCharge g)
  exact hS j hj (hs.common.1.trans (hg.trans he)) (hh.trans he)

lemma sample (W : h.Clear P g l r) {j : Fin n} (hj : h.Cell g l r j) :
    (f.spot C j 1).Mapped (f.spot (C.pivot d₀) j 1) P d₀ P' :=
  U.mapped _ (hj.present W.bound) 1 (right_mem_Icc.mpr zero_le_one)

lemma inward (W : h.Inward P g l r) (Z : h.Passage P' g l r x j j' z)
    (hk : (C.pivot d₀).Room K 2) : h.Inward P' g l r := by
  have hs := U.sample W.toClear Z.left.cell
  exact ⟨Z.toClear,U.split W.split,hs.quiet_new,hk,Z.neg,hs.new_key W.nonzero,
    U.costly W.bound W.costly⟩

end Alignment
end Node
end Hierarchy.Family

end STLC3
