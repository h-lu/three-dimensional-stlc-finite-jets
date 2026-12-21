/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SpotAxes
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


structure Leg where
  sheet : Sheet
  frame : Frame

namespace Leg
variable (D : Leg)

def spot (r : ℝ) : Spot :=
  ⟨fun s => D.sheet.loc D.frame (s,r),fun s => D.sheet.mom D.frame (s,r)⟩

def x := D.sheet.X D.frame
def y := D.sheet.Y D.frame
def z := D.sheet.Z D.frame
def px := D.sheet.P D.frame
def py := D.sheet.Q D.frame
def pz := D.sheet.H D.frame
def time := along tiny D.sheet.τ

structure Motion (Y : Space → Space) : Prop where
  positive : 0 < D.time
  short : D.time ≪ₐ 1
  basic : ∀ r ∈ Icc (0:ℝ) 1, (D.spot r).Basic
  radial : ArcRate D.x (fun r => D.time * (D.spot r).vx Y)
  lateral : ArcRate D.y (fun r => D.time * (D.spot r).vy Y)
  climb : ArcRate D.z (fun r => D.time * (D.spot r).vz Y)

structure Links (E : Leg) : Prop where
  state : (D.spot 1).q =ᶠ[tiny] (E.spot 0).q
  dual : (D.spot 1).p =ᶠ[tiny] (E.spot 0).p

namespace Links
variable {D} {E : Leg} (h : D.Links E)
include h

lemma x : (D.spot 1).x = (E.spot 0).x :=
  along_eq.mpr (h.state.mono fun _ hh => congrArg Prod.fst hh)
lemma y : (D.spot 1).y = (E.spot 0).y :=
  along_eq.mpr (h.state.mono fun _ hh => congrArg (fun q : Space => q.2.1) hh)
lemma z : (D.spot 1).z = (E.spot 0).z :=
  along_eq.mpr (h.state.mono fun _ hh => congrArg (fun q : Space => q.2.2) hh)
lemma px : (D.spot 1).px = (E.spot 0).px :=
  along_eq.mpr (h.dual.mono fun _ hh => congrArg Prod.fst hh)
lemma py : (D.spot 1).py = (E.spot 0).py :=
  along_eq.mpr (h.dual.mono fun _ hh => congrArg (fun q : Space => q.2.1) hh)
lemma pz : (D.spot 1).pz = (E.spot 0).pz :=
  along_eq.mpr (h.dual.mono fun _ hh => congrArg (fun q : Space => q.2.2) hh)

end Links

variable {D}
namespace Motion
variable (h : D.Motion (C.vector i))
include h

lemma slow (hi : X.vertex i 0 = 0)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) : (D.spot u).x ∼ₐ (D.spot v).x :=
  h.radial.slow (fun _ hw => (h.short.bounded _).trans ((h.basic _ hw).vx_slow C hi)) hu hv

lemma fast (hi : F.P (X.vertex i 0) ≠ 0) :
    (D.spot 1).x - (D.spot 0).x ∼ₐ D.time * scalar tiny (C.U i) :=
  h.radial.advance (fun _ hw => ((h.basic _ hw).radix C hi).mul_left _)

lemma duration (hi : F.P (X.vertex i 0) ≠ 0) :
    D.time ≲ₐ |(D.spot 0).x| + |(D.spot 1).x| := by
  have he := h.fast hi
  have hu := (scalar_lower (C.U_ne hi)).mul_left D.time
  rw [mul_one] at hu
  exact hu.trans (he.lower.trans ((right_abs _ _).sub (left_abs _ _)))

end Motion
end Leg
end FastSector

end STLC3
