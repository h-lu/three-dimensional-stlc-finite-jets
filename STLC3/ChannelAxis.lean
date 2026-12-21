/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ChannelConflict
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
  {a t r z b d u v C M : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

variable {s : ℝ} {n₀ k l : ℕ} {P : ℝ → State}

namespace Channel
variable (D : Channel F X i)

variable {v w₁ : State} {W₁ : Field}

lemma matrix (p : State) :
    D.L p = (fderiv ℝ D.Y.T 0 p,fderiv ℝ D.Y.A 0 p,F.Z p) := by
  rw [Coordinates.differential D.inv.forward,D.height.fderiv]

lemma initial :
    D.L (X.vertex i 0) = (rate X i D.Y.T 0,0,0) := by
  have ha := (D.axis.stationary D.Y.axis).self_of_nhds
  have hz := (D.level.stationary D.Y.height).self_of_nhds
  unfold rate at ha hz
  rw [Coordinates.differential D.inv.forward,ha,hz]
  rfl

include D in
lemma initial_ne : F.P (X.vertex i 0) ≠ 0 := by
  intro he
  have hz : F.Z (X.vertex i 0) = 0 :=
    congrArg (fun p : Space => p.2.2) ((D.matrix _).symm.trans D.initial)
  have hv := F.point_coord (X.vertex i 0)
  rw [he,hz] at hv
  have h₀ : X.vertex i 0 = 0 := hv.symm.trans (map_zero F.symm)
  have hp := D.fast
  rw [rate,h₀,map_zero] at hp
  exact lt_irrefl _ hp

lemma transverse_ne (p : State) (h : area F p (X.vertex i 0) ≠ 0) :
    fderiv ℝ D.Y.A 0 p ≠ 0 := by
  intro he
  let r := fderiv ℝ D.Y.T 0 p / rate X i D.Y.T 0
  have hv : p = r • X.vertex i 0 + F.Z p • F.point 0 1 := by
    apply D.L.injective
    rw [map_add,map_smul,map_smul,D.initial,D.up,D.matrix,he]
    ext <;> simp [r,div_mul_cancel₀ _ D.fast.ne']
  apply h
  rw [area,hv,map_add,map_smul,map_smul,Frame.P_point,smul_zero,add_zero,Turn.det_scale,det_self,
    mul_zero]

lemma offset_pos (O : Offset F X i Q b) (ht : Dial (D.Y.A ∘ Q)) :
    0 < fderiv ℝ D.Y.A 0 O.u := by
  have hs := O.eval D.Y.axis D.Y.base.2.1 D.axis
  exact lt_of_le_of_ne (at_scale hs (ht.positive.mono fun _ h => h.le))
    (D.transverse_ne _ (O.area_ne D.initial_ne)).symm

end Channel
end MonotoneChart
end STLC3
