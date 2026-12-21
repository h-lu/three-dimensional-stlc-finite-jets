/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TraceGradient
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

variable {f : Space → ℝ}
namespace Basic
variable (h : S.Basic)
include h


lemma ground_x (hf : AnalyticAt ℝ f 0) :
    S.atPlane (Monom.dx (ground f)) = S.x * S.atPlane (ground (grad f eX)) := by
  apply along_eq.mpr
  filter_upwards [h.projected.eventually hf.eventually_analyticAt] with s hs
  let p := ((S.q s).1,(S.q s).2.1)
  change fderiv ℝ (ground f) p (p.1,0) = p.1 * grad f eX (p.1,p.2,0)
  rw [ground_deriv hs]
  change fderiv ℝ f (p.1,p.2,0) (p.1,0,0) = _
  rw [show (p.1,(0:ℝ),(0:ℝ)) = p.1 • eX by simp [eX],map_smul]
  rfl

lemma ground_y (hf : AnalyticAt ℝ f 0) :
    S.atPlane (Monom.dy (ground f)) = S.y * S.atPlane (ground (grad f eY)) := by
  apply along_eq.mpr
  filter_upwards [h.projected.eventually hf.eventually_analyticAt] with s hs
  let p := ((S.q s).1,(S.q s).2.1)
  change fderiv ℝ (ground f) p (0,p.2) = p.2 * grad f eY (p.1,p.2,0)
  rw [ground_deriv hs]
  change fderiv ℝ f (p.1,p.2,0) (0,p.2,0) = _
  rw [show ((0:ℝ),p.2,(0:ℝ)) = p.2 • eY by simp [eY],map_smul]
  rfl

lemma error_x (hf : AnalyticAt ℝ f 0) :
    S.x*S.eval (grad f eX) - S.atPlane (Monom.dx (ground f)) ≲ₐ S.x*S.z := by
  rw [h.ground_x hf,← mul_sub]
  exact (h.trace_error (grad_an hf _)).mul_left _

lemma error_y (hf : AnalyticAt ℝ f 0) :
    S.y*S.eval (grad f eY) - S.atPlane (Monom.dy (ground f)) ≲ₐ S.y*S.z := by
  rw [h.ground_y hf,← mul_sub]
  exact (h.trace_error (grad_an hf _)).mul_left _

lemma gradient (hf : AnalyticAt ℝ f 0) (hc : S.Controlled (ground f) R) (hz : S.z ≲ₐ R) :
    S.eval f ≲ₐ R ∧ S.x*S.eval (grad f eX) ≲ₐ R ∧ S.y*S.eval (grad f eY) ≲ₐ R :=
  ⟨add_diff ((h.trace_error hf).trans hz) hc.1,
    add_diff ((h.error_x hf).trans ((h.small.weak.bounded _).trans hz)) hc.2.1,
    add_diff ((h.error_y hf).trans ((h.thin.weak.bounded _).trans hz)) hc.2.2⟩

end Basic
end Spot
end FastSector

end STLC3
