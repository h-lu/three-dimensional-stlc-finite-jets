/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FrameStretch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Frame
open Scale Tame Tame.Radius Tame.Preparation Transport
variable (F : Frame) (U V : Value tiny) (s : ℝ)

@[simp] lemma stretch_x (v : State) : F.X₁ (F.stretch U V s v) = F.X₁ v / unitFn U s := by
  change F.X₁ (F.diag _ _ v) = _
  rw [diag_x,div_eq_inv_mul]

@[simp] lemma stretch_y (v : State) : F.Y₁ (F.stretch U V s v) = F.Y₁ v / unitFn V s := by
  change F.Y₁ (F.diag _ _ v) = _
  rw [diag_y,div_eq_inv_mul]

@[simp] lemma stretch_z (v : State) : F.Z (F.stretch U V s v) = F.Z v / unitFn V s := by
  change F.Z (F.diag _ _ v) = _
  rw [diag_z,div_eq_inv_mul]

@[simp] lemma stretch_ex : F.stretch U V s F.ex = (unitFn U s)⁻¹ • F.ex := by
  apply F.by_coords <;> simp

@[simp] lemma stretch_ey : F.stretch U V s F.ey = (unitFn V s)⁻¹ • F.ey := by
  apply F.by_coords <;> simp

@[simp] lemma stretch_ez : F.stretch U V s F.ez = (unitFn V s)⁻¹ • F.ez := by
  apply F.by_coords <;> simp

@[simp] lemma return_ex : (F.stretch U V s).symm F.ex = unitFn U s • F.ex := by
  change F.diag _ _ _ = _
  apply F.by_coords <;> simp

@[simp] lemma return_ey : (F.stretch U V s).symm F.ey = unitFn V s • F.ey := by
  change F.diag _ _ _ = _
  apply F.by_coords <;> simp

@[simp] lemma return_ez : (F.stretch U V s).symm F.ez = unitFn V s • F.ez := by
  change F.diag _ _ _ = _
  apply F.by_coords <;> simp

lemma stretch_plane : PreservesPlane F (F.stretch U V s) := by
  apply preserves_of_vertical
  change F.P (F.stretch U V s F.ez) = 0
  rw [stretch_ez,map_smul]
  simp [ez]

lemma stretch_ref {W : Field} {x : State} (he : W x = F.ex) :
    units (F.stretch U V s) (unitFn U s) W (F.stretch U V s x) = F.ex := by
  rw [units_at,he,stretch_ex,smul_smul,mul_inv_cancel₀ (unit_pos U s).ne',one_smul]

end Frame

end STLC3
