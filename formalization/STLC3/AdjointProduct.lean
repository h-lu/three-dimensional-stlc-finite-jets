/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AdjointArc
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

namespace Spot
variable {S D : Spot}


def Xrate (S : Spot) (Y : Space → Space) :=
  S.vx Y * S.px - S.x * S.pay (push Y eX)
def Yrate (S : Spot) (Y : Space → Space) :=
  S.vy Y * S.py - S.y * S.pay (push Y eY)

end Spot
end FastSector

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Leg
variable {D E : Leg}


def Xp (D : Leg) (z : Domain) := D.x z * D.px z
def Yp (D : Leg) (z : Domain) := D.y z * D.py z

lemma arc_Xp (D : Leg) (u : ℝ) : arc D.Xp u = (D.spot u).Xp := rfl
lemma arc_Yp (D : Leg) (u : ℝ) : arc D.Yp u = (D.spot u).Yp := rfl

structure Adjoint (D : Leg) (Y : Space → Space) : Prop where
  row : ∀ v, ArcRate (D.test v) (fun ρ => -(D.time * (D.spot ρ).pay (push Y v)))

namespace Adjoint
variable (h : D.Adjoint Y)
include h
lemma horizontal (hm : D.Motion Y) :
    ArcRate D.Xp (fun ρ => D.time * (D.spot ρ).Xrate Y) := by
  have he := h.row eX
  rw [test_x] at he
  apply (hm.radial.product he).rename
  intro ρ
  rw [arc_x,show arc D.px ρ = (D.spot ρ).px from rfl,Spot.Xrate]
  ring

lemma transverse (hm : D.Motion Y) :
    ArcRate D.Yp (fun ρ => D.time * (D.spot ρ).Yrate Y) := by
  have he := h.row eY
  rw [test_y] at he
  apply (hm.lateral.product he).rename
  intro ρ
  rw [arc_y,show arc D.py ρ = (D.spot ρ).py from rfl,Spot.Yrate]
  ring

end Adjoint
end Leg
end FastSector

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}


lemma Record.dual_rates (C : Lens V) (hj : f.Live j) :
    (f.leg C j).Adjoint (C.vector (i j)) := ⟨Record.adjoint C hj⟩

end Hierarchy.Family

end STLC3
