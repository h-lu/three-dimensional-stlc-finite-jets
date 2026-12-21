/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SplitControl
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


variable {x z : Fin n} {τ' : Bool} 

lemma Play.next (hj : h.Play P g l r τ j) (hx : h.Play P g l r τ' x) (he : j < x) :
    ∃ y, y ≤ x ∧ (h.Play P g l r τ y ∨ h.Play P g l r (!τ) y) ∧
      j < y ∧ Gap f P j y := by
  classical
  let U := Finset.univ.filter (fun y => j < y ∧ f.Live y ∧ ¬Resting P (i y))
  have hx' : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,hx.cell.2,hx.active⟩
  let y := U.min' ⟨_,hx'⟩
  have hy : y ∈ U := U.min'_mem _
  obtain ⟨hyj,hL,hA⟩ := (Finset.mem_filter.mp hy).2
  have hyx : y ≤ x := U.min'_le _ hx'
  have hc := hj.cell.between hx.cell ⟨hyj.le,hyx⟩ hL
  refine ⟨y,hyx,(role_or hA τ).imp (Play.mk hc) (Play.mk hc),hyj,?_⟩
  intro z hz h
  exact Classical.byContradiction fun hn => hz.2.not_ge (U.min'_le _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz.1,h,hn⟩))

lemma Play.prev (hj : h.Play P g l r τ j) (hx : h.Play P g l r τ' x) (he : x < j) :
    ∃ y, x ≤ y ∧ (h.Play P g l r τ y ∨ h.Play P g l r (!τ) y) ∧
      y < j ∧ Gap f P y j := by
  classical
  let U := Finset.univ.filter (fun y => y < j ∧ f.Live y ∧ ¬Resting P (i y))
  have hx' : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,hx.cell.2,hx.active⟩
  let y := U.max' ⟨_,hx'⟩
  have hy : y ∈ U := U.max'_mem _
  obtain ⟨hyj,hL,hA⟩ := (Finset.mem_filter.mp hy).2
  have hyx : x ≤ y := U.le_max' _ hx'
  have hc := hx.cell.between hj.cell ⟨hyx,hyj.le⟩ hL
  refine ⟨y,hyx,(role_or hA τ).imp (Play.mk hc) (Play.mk hc),hyj,?_⟩
  intro z hz h
  exact Classical.byContradiction fun hn => hz.1.not_ge (U.le_max' _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz.2,h,hn⟩))

lemma Centered.within (hj : h.Centered P g l r τ j) (hz : h.Centered P g l r τ z)
    (hx : h.Play P g l r τ x) (he : x ∈ Icc j z) : h.Centered P g l r τ x := by
  obtain ⟨u,hu,hl⟩ := hj.earlier
  obtain ⟨v,hv,hr⟩ := hz.later
  exact ⟨hx,⟨_,hu,hl.trans_le he.1⟩,⟨_,hv,he.2.trans_lt hr⟩⟩

lemma Centered.stop (hj : h.Centered P g l r τ j) :
    ∃ y z, h.Centered P g l r τ y ∧ h.Play P g l r (!τ) z ∧
      h.Thread P g l r τ j y ∧ y < z ∧ Gap f P y z := by
  obtain ⟨x,hx,he⟩ := hj.later
  obtain ⟨y,z,_,hz,J,hyz,hg⟩ := hj.toPlay.leave hx he
  obtain ⟨u,hu,hl⟩ := hj.earlier
  exact ⟨y,z,⟨J.stop,⟨_,hu,hl.trans_le J.order⟩,⟨_,hz,hyz⟩⟩,hz,J,hyz,hg⟩

lemma Centered.start (hj : h.Centered P g l r τ j) :
    ∃ z y, h.Play P g l r (!τ) z ∧ h.Centered P g l r τ y ∧
      h.Thread P g l r τ y j ∧ z < y ∧ Gap f P z y := by
  obtain ⟨x,hx,he⟩ := hj.earlier
  obtain ⟨z,y,_,hz,J,hzy,hg⟩ := hj.toPlay.enter hx he
  obtain ⟨u,hu,hl⟩ := hj.later
  exact ⟨z,y,hz,⟨J.start,⟨_,hz,hzy⟩,⟨_,hu,J.order.trans_lt hl⟩⟩,J,hzy,hg⟩

end Node
end Hierarchy.Family

end STLC3
