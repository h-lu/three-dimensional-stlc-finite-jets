/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StretchReading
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
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {M : Value tiny} {a : ℝ → ℝ} {v : ℝ → E}

lemma fixed_vector (ha : along tiny a ≲ₐ M) (x : E) :
    mag tiny (fun s => a s • x) ≲ₐ M := by
  simpa only [mul_one] using smul_bound ha (mag_const x)

lemma fixed_clm (L : E →L[ℝ] H) (hv : mag tiny v ≲ₐ M) :
    mag tiny (fun s => L (v s)) ≲ₐ M := by
  simpa only [one_mul] using mag_mul (mag_const L) hv

lemma fixed_smulRight (L : State →L[ℝ] ℝ) (hv : mag tiny v ≲ₐ M) :
    mag tiny (fun s => L.smulRight (v s)) ≲ₐ M :=
  fixed_clm (ContinuousLinearMap.smulRightL ℝ State E L) hv

end Scale

namespace Frame
open Scale Tame Tame.Radius Tame.Preparation Transport
variable (F : Frame) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → State} {D : ℝ → State →L[ℝ] E} {p : ℝ → Axis} {M : Value tiny}

lemma vector_bound (hx : along tiny (fun s => F.X₁ (v s)) ≲ₐ M)
    (hy : along tiny (fun s => F.Y₁ (v s)) ≲ₐ M)
    (hz : along tiny (fun s => F.Z (v s)) ≲ₐ M) :
    mag tiny v ≲ₐ M := by
  simpa only [F.expand] using mag_sum (mag_sum (fixed_vector hx F.ex)
    (fixed_vector hy F.ey)) (fixed_vector hz F.ez)

lemma map_bound (hx : mag tiny (fun s => D s F.ex) ≲ₐ M)
    (hy : mag tiny (fun s => D s F.ey) ≲ₐ M)
    (hz : mag tiny (fun s => D s F.ez) ≲ₐ M) :
    mag tiny D ≲ₐ M := by
  have he (s : ℝ) : F.X₁.smulRight (D s F.ex) + F.Y₁.smulRight (D s F.ey) +
      F.Z.smulRight (D s F.ez) = D s := by
    apply ContinuousLinearMap.ext
    intro x
    simpa only [map_add,map_smul,add_apply,
      ContinuousLinearMap.smulRight_apply] using congrArg (D s) (F.expand x)
  simpa only [he] using mag_sum (mag_sum (fixed_smulRight F.X₁ hx)
    (fixed_smulRight F.Y₁ hy)) (fixed_smulRight F.Z hz)

lemma axis_bound (hx : along tiny (fun s => p s F.ex) ≲ₐ M)
    (hy : along tiny (fun s => p s F.ey) ≲ₐ M)
    (hz : along tiny (fun s => p s F.ez) ≲ₐ M) :
    mag tiny p ≲ₐ M := by
  apply F.map_bound <;> rw [mag_real,Dominated.abs_left] <;> assumption

end Frame

end STLC3
