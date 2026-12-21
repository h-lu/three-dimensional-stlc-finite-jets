/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DualAxis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular
variable {m : ℕ} {X : System m} {i j : Label m} {x y p q : State}
  {a t r z b d u v C M D : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B H h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {A Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {T U φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

/-- Two transverse first integrals for a fast field. W fixes the
scale of the horizontal coordinate and need not itself be a velocity. -/
structure Anchor (F : Frame) (X : System m) (i : Label m) (W : State) where
  T : State → ℝ
  Z : State → ℝ
  apart : Apart F (X.vertex i 0) W
  flat : F.Z (X.vertex i 0) = 0
  time : AnalyticAt ℝ T 0
  height : AnalyticAt ℝ Z 0
  time₀ : T 0 = 0
  height₀ : Z 0 = 0
  dt : HasFDerivAt T (dual F (X.vertex i 0) W) 0
  dz : HasFDerivAt Z F.Z 0
  hold_t : Integral X i T
  hold_z : Integral X i Z

namespace Anchor
lemma exists_of_fast (ha : Apart F (X.vertex i 0) W) (hf : F.Z (X.vertex i 0) = 0) :
    Nonempty (Anchor F X i W) := by
  obtain ⟨D⟩ := transit_exists (X := X) (i := i) (L := dual F W (X.vertex i 0))
    (show dual F W (X.vertex i 0) (X.vertex i 0) ≠ 0 from (dual_unit ha.symm).trans_ne one_ne_zero)
  exact ⟨⟨_,_,ha,hf,CutField.analytic D _,CutField.analytic D _,CutField.zero D _,
    CutField.zero D _,CutField.differential D (dual_zero _ _ _),CutField.differential D hf,
    CutField.integral D _,CutField.integral D _⟩⟩

def reverse (U : Anchor F X i (X.vertex j 0)) :
    Anchor F.flip X.opposite i (X.opposite.vertex j 0) where
  T := -U.T
  Z := -U.Z
  apart := by rw [System.opposite_vertex,System.opposite_vertex]; exact U.apart.reverse
  flat := by simp [U.flat]
  time := U.time.neg
  height := U.height.neg
  time₀ := by simp [U.time₀]
  height₀ := by simp [U.height₀]
  dt := by rw [System.opposite_vertex,System.opposite_vertex,dual_reverse]; exact U.dt.neg
  dz := U.dz.neg
  hold_t := U.hold_t.reverse
  hold_z := U.hold_z.reverse

variable (U : Anchor F X i (X.vertex j 0)) (V : Anchor F X j (X.vertex i 0))

def coords : Coordinates where
  T := U.T
  A := V.T
  Z := U.Z
  base := ⟨U.time₀,V.time₀,U.height₀⟩
  time := U.time
  axis := V.time
  height := U.height

lemma box : ∃ B : DualBox X i j F, B.Y = U.coords V := by
  obtain ⟨L,hL⟩ := coordinates_equiv (dual_zero _ _ _) (dual_unit V.apart) U.flat
    (dual_unit U.apart) (dual_zero _ _ _) V.flat (dual_up _ _ _) (dual_up _ _ _) (F.Z_point _ _)
  have hd : HasFDerivAt (U.coords V).read L.toContinuousLinearMap 0 := by
    have he : L.toContinuousLinearMap =
        (dual F (X.vertex i 0) (X.vertex j 0)).prod
          ((dual F (X.vertex j 0) (X.vertex i 0)).prod F.Z) := ContinuousLinearMap.ext hL
    rw [he]
    exact U.dt.prodMk (V.dt.prodMk U.dz)
  obtain ⟨I,hI⟩ := Coordinates.inverse hd
  refine ⟨⟨_,L,I,hI,?_,?_,?_,?_,U.hold_t,U.hold_z,V.hold_t⟩,rfl⟩
  · rw [hL,dual_zero,dual_unit V.apart,U.flat]
  · rw [hL,dual_zero,dual_unit U.apart,V.flat]
  · rw [hL,dual_up,dual_up,Frame.Z_point]
  intro p
  rw [hL]

end Anchor
end MonotoneChart
end STLC3
