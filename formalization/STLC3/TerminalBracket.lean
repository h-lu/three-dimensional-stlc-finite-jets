/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RelatedFields
public import STLC3.MovingWeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K) (j : Fin n)

/-- Slot field transported to the end of the word, durations held fixed. -/
def terminal (s : ℝ) (j : Fin n) : Field := fun x => column i X j (f.dur s,x)

lemma terminal_analytic (h : f.moving.Regular i X (f.center s)) :
    AnalyticAt ℝ (f.terminal s j) (f.stop s) :=
  (h.good.push j).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

lemma terminal_row (h : f.moving.Regular i X (f.center s)) (v : State) :
    (f.extended s h).ξ j v = f.covector s (fderiv ℝ (f.terminal s j) (f.stop s) v) := by
  have he : AnalyticAt ℝ (column i X j) (f.dur s,f.stop s) := h.good.push j
  unfold terminal
  rw [SecondOrder.slice_eq he]
  rfl

lemma terminal_eq (h : f.moving.Regular i X (f.center s)) :
    (f.extended s h).D ((f.extended s h).e j) = f.terminal s j (f.stop s) :=
  h.first.self_of_nhds j

lemma terminal_cross (h : f.moving.Regular i X (f.center s)) (k : Fin n) :
    (f.extended s h).cross j k = f.covector s
      (VectorField.lieBracket ℝ (f.terminal s j) (f.terminal s k) (f.stop s)) := by
  rw [Data.cross,f.terminal_row k h,f.terminal_row j h,f.terminal_eq j h,
    f.terminal_eq k h,VectorField.lieBracket,map_sub]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {φ : E → State} {V W : E → E} {x : E} {d e : ℝ} {k : Fin n}

/-- The same terminal Hessian row difference can be computed in any
common chart, even when its space and duration scales depend on s. -/
lemma related_cross (h : f.moving.Regular i X (f.center s)) (hφ : φ x = f.stop s)
    (hu : Relates φ x V (d • f.terminal s j)) (hz : Relates φ x W (e • f.terminal s k))
    (hv : DifferentiableAt ℝ V x) (hw : DifferentiableAt ℝ W x) :
    f.covector s (fderiv ℝ φ x (VectorField.lieBracket ℝ V W x)) =
      d * e * (f.extended s h).cross j k := by
  have hi := (f.terminal_analytic j h).differentiableAt
  have hk := (f.terminal_analytic k h).differentiableAt
  rw [hu.lie hz hv hw (by rw [hφ]; exact hi.const_smul d) (by rw [hφ]; exact hk.const_smul e),
    hφ,VectorField.lieBracket_const_smul_left hi,VectorField.lieBracket_const_smul_right hk,
    f.terminal_cross j h k]
  simp only [map_smul,smul_eq_mul,mul_assoc]

end Hierarchy.Family
end STLC3
