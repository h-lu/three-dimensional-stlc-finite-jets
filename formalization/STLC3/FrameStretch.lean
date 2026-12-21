/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FixedWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
open Tame Tame.Radius Tame.Preparation
variable {x : Value tiny}

lemma Named.secure (h : Named x) (hp : 0 < x) :
    ∃ f, one.known f ∧ (∀ s, 0 < f s) ∧ along tiny f = x := by
  obtain ⟨f,hf,he,hx⟩ := h.represented hp
  let g := fun s => if 0 < f s then f s else 1
  have hg : f =ᶠ[𝓝[>] (0:ℝ)] g := he.mono fun _ hs => (ite_eq_left hs).symm
  refine ⟨g,one.congr hf hg,?_,(along_eq.mpr (hg.filter_mono tiny_le)).symm.trans hx⟩
  intro s
  unfold g
  split
  · assumption
  exact zero_lt_one

/-- Positive representatives, also defined away from the chosen germ. -/
def unitFn (x : Value tiny) : ℝ → ℝ := by
  classical
  exact if h : Named x ∧ 0 < x then (h.1.secure h.2).choose else fun _ => 1

lemma unit_pos (x : Value tiny) (s : ℝ) : 0 < unitFn x s := by
  unfold unitFn
  split
  next h => exact (h.1.secure h.2).choose_spec.2.1 _
  exact zero_lt_one

lemma unit_known (x : Value tiny) : one.known (unitFn x) := by
  by_cases h : Named x ∧ 0 < x
  · simpa only [unitFn,dite_eq_left h] using (h.1.secure h.2).choose_spec.1
  simpa only [unitFn,dite_eq_right h] using one.const 1

lemma Named.realize (h : Named x) (hp : 0 < x) : along tiny (unitFn x) = x := by
  have he : Named x ∧ 0 < x := ⟨h,hp⟩
  simpa only [unitFn,dite_eq_left he] using (h.secure hp).choose_spec.2.2

end Scale

namespace Frame
open Scale Tame Tame.Radius Tame.Preparation Transport
variable (F : Frame) (U V : Value tiny) (s : ℝ)

def diag (a b : ℝ) : State →L[ℝ] State :=
  a • F.X₁.smulRight F.ex + b • (F.Y₁.smulRight F.ey + F.Z.smulRight F.ez)

@[simp] lemma diag_x (a b : ℝ) (v : State) : F.X₁ (F.diag a b v) = a * F.X₁ v := by
  simp [diag]

@[simp] lemma diag_y (a b : ℝ) (v : State) : F.Y₁ (F.diag a b v) = b * F.Y₁ v := by
  simp [diag]

@[simp] lemma diag_z (a b : ℝ) (v : State) : F.Z (F.diag a b v) = b * F.Z v := by
  simp [diag]

def stretch : BasisMap where
  toFun := F.diag (unitFn U s)⁻¹ (unitFn V s)⁻¹
  invFun := F.diag (unitFn U s) (unitFn V s)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv := by
    intro x
    apply F.by_coords <;> simp [(unit_pos U s).ne',(unit_pos V s).ne']
  right_inv := by
    intro x
    apply F.by_coords <;> simp [(unit_pos U s).ne',(unit_pos V s).ne']
  continuous_toFun := (F.diag _ _).continuous
  continuous_invFun := (F.diag _ _).continuous

lemma diag_known {a b : ℝ → ℝ} (ha : one.known a) (hb : one.known b) :
    one.Tuple (fun s => F.diag (a s) (b s)) := by
  intro L
  simp only [diag,map_add,map_smul,smul_eq_mul]
  exact one.add (one.mul ha (one.const _)) (one.mul hb (one.const _))

lemma stretch_known : one.Tuple (fun s => (F.stretch U V s).toContinuousLinearMap) :=
  F.diag_known (one.inv (unit_known U)) (one.inv (unit_known V))

lemma symm_known : one.Tuple (fun s => (F.stretch U V s).symm.toContinuousLinearMap) :=
  F.diag_known (unit_known U) (unit_known V)

end Frame

end STLC3
