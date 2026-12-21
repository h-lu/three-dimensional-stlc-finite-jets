/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RadialLower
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

lemma role_or (he : ¬Resting P d) (τ : Bool) : (d,τ) ∈ P.roles ∨ (d,!τ) ∈ P.roles := by
  obtain ⟨b,hb⟩ := Resting.active he
  cases b <;> cases τ <;> first | exact .inl hb | exact .inr hb

lemma Play.enter (hj : h.Play P g l r τ j) (hx : h.Play P g l r (!τ) x) (he : x < j) :
    ∃ z y, x ≤ z ∧ h.Play P g l r (!τ) z ∧ h.Thread P g l r τ y j ∧
      z < y ∧ Gap f P z y := by
  classical
  let U := Finset.univ.filter (fun y => h.Play P g l r (!τ) y ∧ y < j)
  have hx' : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,he⟩
  let z := U.max' ⟨_,hx'⟩
  have hz' : z ∈ U := U.max'_mem _
  obtain ⟨hz,hzj⟩ := (Finset.mem_filter.mp hz').2
  have hl : x ≤ z := U.le_max' _ hx'
  have hh (y : Fin n) (hy : y ∈ Ioc z j) (ha : f.Live y) (hn : ¬Resting P (i y)) :
      h.Play P g l r τ y := by
    rcases hy.2.eq_or_lt with rfl|hyj
    · exact hj
    have hc := hz.cell.between hj.cell ⟨hy.1.le,hyj.le⟩ ha
    refine ⟨hc,(role_or hn τ).resolve_right fun h => hy.1.not_ge ?_⟩
    exact U.le_max' y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨hc,h⟩,hyj⟩)
  let E := Finset.univ.filter (fun y => z < y ∧ h.Play P g l r τ y)
  have hj' : j ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzj,hj⟩
  let y := E.min' ⟨_,hj'⟩
  have hy' : y ∈ E := E.min'_mem _
  obtain ⟨hzy,hy⟩ := (Finset.mem_filter.mp hy').2
  have hyj : y ≤ j := E.min'_le _ hj'
  refine ⟨z,y,hl,hz,⟨hy,hj,hyj,fun u hu ha hn =>
    (hh u ⟨hzy.trans_le hu.1,hu.2⟩ ha hn).mem⟩,hzy,?_⟩
  intro u hu ha
  by_contra hn
  exact hu.2.not_ge (E.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu.1,
    hh u ⟨hu.1,hu.2.le.trans hyj⟩ ha hn⟩))

end Node
end Hierarchy.Family

end STLC3
