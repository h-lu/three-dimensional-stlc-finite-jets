/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TestEstimate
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



theorem Zone.prefY (Z : h.Zone P l r) (A : f.Scene b α μ R k)
    (hj : h.Present l r j) (hi : (i j,true) ∈ P.roles) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    f.bill j ≲ₐ (f.spot C j ρ).y := by
  obtain ⟨g,_,_,x,rfl⟩ := hj.group Z.bound
  let G := h.group g
  have hu := G.on x (fixed_inside hρ)
  have ha := (Z.move.active _ hj).point _ hρ
  have hh := (Z.point _ hj _ hρ).horizontal hi
  let d : FastLabel F X := ⟨_,ha.plane hh.1⟩
  let D := H.box V.side d
  have he := ((A.prefix_slot D (G.live x) rfl hu).trans (A.fast_slot D (G.live x) rfl hu).1).trans
    (Window.det_lower A V (G.live x) hu)
  rw [← Dominated.abs_right,G.box_area_abs V x (fixed_inside hρ),Dominated.abs_right] at he
  have ht := he.trans (G.rotation_bound C x hρ)
  rw [← Record.spin] at ht
  rw [bill_after]
  exact ht.trans ((ha.horizontal_spin hh.1 hh.2).size.1.trans
    (Dominated.neg_left.mpr (ha.toBasic.yrate.1.mul_bound (scalar_size _ _))))

end Node
end Hierarchy.Family

end STLC3
