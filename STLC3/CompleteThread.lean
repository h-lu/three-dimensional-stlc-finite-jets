/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.EventWidth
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

lemma Thread.link (J : h.Thread P g l r τ j y) (L : h.Thread P g l r τ y j') :
    h.Thread P g l r τ j j' := by
  refine ⟨J.start,L.stop,J.order.trans L.order,?_⟩
  intro w hw
  rcases le_total w y with hle|hle
  · exact J.inside _ ⟨hw.1,hle⟩
  exact L.inside _ ⟨hle,hw.2⟩

structure Complete (h : f.Node a I) (P : FastSector.Pattern C) (g : Fin B) (l r : ℕ)
    (τ : Bool) (x j j' z : Fin n) : Prop where
  left : h.Play P g l r (!τ) x
  right : h.Play P g l r (!τ) z
  path : h.Thread P g l r τ j j'
  before : x < j
  after : j' < z
  first : Gap f P x j
  last : Gap f P j' z

lemma Centered.complete (hj : h.Centered P g l r τ y) :
    ∃ x j j' z, h.Complete P g l r τ x j j' z ∧ y ∈ Icc j j' := by
  obtain ⟨x,j,hx,_,J,he,hg⟩ := hj.start
  obtain ⟨j',z,_,hz,L,hl,hh⟩ := hj.stop
  exact ⟨x,j,j',z,⟨hx,hz,J.link L,he,hl,hg,hh⟩,J.order,L.order⟩

lemma Play.enclose {u v : Fin n} (hj : h.Play P g l r τ y)
    (hu : h.Play P g l r (!τ) u) (hv : h.Play P g l r (!τ) v) (he : u < y) (hl : y < v) :
    ∃ x j j' z, h.Complete P g l r τ x j j' z ∧ y ∈ Icc j j' ∧ u ≤ x ∧ z ≤ v := by
  obtain ⟨x,j,hux,hx,J,hxj,hg⟩ := hj.enter hu he
  obtain ⟨j',z,hzv,hz,L,hjz,hh⟩ := hj.leave hv hl
  exact ⟨x,j,j',z,⟨hx,hz,J.link L,hxj,hjz,hg,hh⟩,⟨J.order,L.order⟩,hux,hzv⟩

namespace Complete
variable (J : h.Complete P g l r τ x j j' z)
include J

lemma centered (hy : h.Play P g l r τ y) (he : y ∈ Icc j j') :
    h.Centered P g l r τ y :=
  ⟨hy,⟨_,J.left,J.before.trans_le he.1⟩,⟨_,J.right,he.2.trans_lt J.after⟩⟩

lemma start : h.Centered P g l r τ j := J.centered J.path.start (left_mem_Icc.mpr J.path.order)
lemma stop : h.Centered P g l r τ j' := J.centered J.path.stop (right_mem_Icc.mpr J.path.order)
lemma order : x < z := (J.before.trans_le J.path.order).trans J.after

end Complete
end Node
end Hierarchy.Family

end STLC3
