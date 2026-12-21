/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ThreadEntrance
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

variable {x z : Fin n}

lemma Play.leave (hj : h.Play P g l r τ j) (hx : h.Play P g l r (!τ) x) (he : j < x) :
    ∃ y z, z ≤ x ∧ h.Play P g l r (!τ) z ∧ h.Thread P g l r τ j y ∧
      y < z ∧ Gap f P y z := by
  classical
  let U := Finset.univ.filter (fun y => h.Play P g l r (!τ) y ∧ j < y)
  have hx' : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,he⟩
  let z := U.min' ⟨_,hx'⟩
  have hz' : z ∈ U := U.min'_mem _
  obtain ⟨hz,hjz⟩ := (Finset.mem_filter.mp hz').2
  have hl : z ≤ x := U.min'_le _ hx'
  have hh (y : Fin n) (hy : y ∈ Ico j z) (ha : f.Live y) (hn : ¬Resting P (i y)) :
      h.Play P g l r τ y := by
    rcases hy.1.eq_or_lt with rfl|hjy
    · exact hj
    have hc := hj.cell.between hz.cell ⟨hjy.le,hy.2.le⟩ ha
    refine ⟨hc,(role_or hn τ).resolve_right fun h => hy.2.not_ge ?_⟩
    exact U.min'_le y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨hc,h⟩,hjy⟩)
  let E := Finset.univ.filter (fun y => y < z ∧ h.Play P g l r τ y)
  have hj' : j ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjz,hj⟩
  let y := E.max' ⟨_,hj'⟩
  have hy' : y ∈ E := E.max'_mem _
  obtain ⟨hyz,hy⟩ := (Finset.mem_filter.mp hy').2
  have hjy : j ≤ y := E.le_max' _ hj'
  refine ⟨y,z,hl,hz,⟨hj,hy,hjy,fun u hu ha hn =>
    (hh u ⟨hu.1,hu.2.trans_lt hyz⟩ ha hn).mem⟩,hyz,?_⟩
  intro u hu ha
  by_contra hn
  exact hu.1.not_ge (E.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu.2,
    hh u ⟨hjy.trans hu.1.le,hu.2⟩ ha hn⟩))

end Node
end Hierarchy.Family

end STLC3
