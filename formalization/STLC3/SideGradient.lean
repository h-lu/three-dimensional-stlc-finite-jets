/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AxisGradient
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


lemma axial_bound (C : Lens V) (hr : AxisChoice.Ready F X) (i : Label m) :
    along tiny (fun s => radial (fun x => C.f i (x,0)) (S.q s).1) ≲ₐ S.size V i := by
  rw [size]
  cases ho : V.order i with
  | none =>
    have hh : (fun x => C.f i (x,0)) =ᶠ[𝓝 0] 0 := (C.axis_zero hr ho).mono fun _ he => he.1
    have he : along tiny (fun s => radial (fun x => C.f i (x,0)) (S.q s).1) = 0 := by
      apply along_eq.mpr
      filter_upwards [h.along_x.eventually hh.deriv] with s hs
      change (S.q s).1 • deriv (fun x => C.f i (x,0)) (S.q s).1 = 0
      simp [hs]
    rw [he]; exact no_size _
  | some k =>
    exact add_diff (h.axial_deriv C hr ho).weak ((scalar_size _ _).bounded _)

lemma side_bound (C : Lens V) (hr : AxisChoice.Ready F X) (i : Label m)
    (hs : S.size V i ≲ₐ R) (hy : S.y ≲ₐ R) (hz : S.z ≲ₐ R) :
    S.vy (C.vector i) ≲ₐ R ∧ S.x*S.eval (grad (C.f i) eX) ≲ₐ R := by
  have hh := (h.axis_bounds C hr i).1
  exact ⟨hh.trans ((Dominated.abs_left.mpr hs).add (abs_sum hy hz)),
    add_diff ((h.axis_gradient (C.f_an i)).trans ((h.small.weak.bounded _).trans (abs_sum hy hz)))
      ((h.axial_bound C hr i).trans hs)⟩

lemma side_deriv (C : Lens V) (hr : AxisChoice.Ready F X) (ho : V.order i = some k)
    (hy : S.y ≪ₐ S.x^k) (hz : S.z ≪ₐ S.x^k) :
    S.x*S.eval (grad (C.f i) eX) - scalar tiny k * S.vy (C.vector i) ≪ₐ S.x^k := by
  have hh := ((h.axis_gradient (C.f_an i)).faint
    (Faint.unit_mul h.small.weak (hy.sum_small hz))).step (h.axial_deriv C hr ho)
  have he := h.transverse C hr ho hy hz
  have ht := he.error.trans (scalar_factor (C.side_lead hr ho).1 _).1
  rw [show scalar tiny (k*C.side i k) = scalar tiny k * scalar tiny (C.side i k) from rfl,
    mul_assoc] at hh
  apply hh.step
  rw [← mul_sub]
  exact Faint.unit_mul (scalar_size _ _) ht.reverse

end Basic
end Spot
end FastSector

end STLC3
