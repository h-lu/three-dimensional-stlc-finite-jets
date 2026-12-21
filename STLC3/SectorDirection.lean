/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AxisExpansion
public import STLC3.PowerCrossing
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace FastSector
open MonotoneChart Turn Crossing
variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
    {u v w : Plane} {q : State} {p r : State → ℝ} {c : ℝ}


structure Direction (F : Frame) (X : System m) where
  W : Plane
  transverse : ∀ i : FastLabel F X, det (F.P (X.vertex i 0)) W ≠ 0

namespace Direction

lemma another (F : Frame) (X : System m) (hu : u ≠ 0) :
    ∃ U : Direction F X, det u U.W ≠ 0 := by
  let d : Option (FastLabel F X) → Plane := fun a => a.elim u (fun i => F.P (X.vertex i 0))
  have hd (a) : d a ≠ 0 := by
    cases a with
    | none => exact hu
    | some i => exact i.property
  let P := fun a => LinearMap.ker (Crossing.side (d a)).toLinearMap
  have hp (a) : P a ≠ ⊤ := by
    intro h
    have hh : F.P (F.horizontal (d a)) ≠ 0 := by simpa using hd a
    obtain ⟨y,hy⟩ := apart_exists hh
    have hm : F.P y ∈ P a := by rw [h]; trivial
    apply hy
    rw [MonotoneChart.area,Frame.horizontal_apply,Frame.P_point]
    exact hm
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P hp
  exact ⟨⟨x,fun i => hx (some i)⟩,hx none⟩

theorem pair (F : Frame) (X : System m) :
    ∃ U V : Direction F X, det U.W V.W ≠ 0 := by
  obtain ⟨x,hx⟩ := exists_ne (0:Plane)
  obtain ⟨U,hU⟩ := another F X hx
  have hu : U.W ≠ 0 := fun h => hU (by simp [h,det])
  exact ⟨U,another F X hu⟩

variable (U : Direction F X)

lemma apart (i : FastLabel F X) : Apart F (X.vertex i 0) (F.horizontal U.W) := by
  rw [Apart,MonotoneChart.area,Frame.horizontal_apply,Frame.P_point]
  exact U.transverse i

def line : Axis := Crossing.line F U.W

lemma line_ne (i : FastLabel F X) : U.line (X.vertex i 0) ≠ 0 := by
  rw [line,line_eq,det_swap]
  exact neg_ne_zero.mpr (U.transverse i)

lemma level : Level F U.line := line_level _ _

end Direction
end FastSector
end STLC3
