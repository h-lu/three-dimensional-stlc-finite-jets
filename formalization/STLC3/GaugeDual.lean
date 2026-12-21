/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GaugeBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport.FlowWord
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip SecondOrder
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {e b : κ}
    {o : κ → Option ℕ} {i j a : Fin n} {u v : ℝ → ℝ}
    {w : ℝ} {L : Axis} {R S M H : Value tiny} {W : Field}
variable {T : Gauge κ} {B : Set κ}

namespace Gauge
variable (T : Gauge κ) (G : FlowWord κ n) (i : Fin n) (u : ℝ → ℝ)

def liftDual (s : ℝ) (p : Axis) : Axis :=
  (unitFn T.V s)⁻¹ • p.comp (G.F.stretch T.U T.V s).symm.toContinuousLinearMap

lemma dual_eq (s : ℝ) : ((T.site G i u).B s).p = T.liftDual G s (G.p i u s) := rfl

lemma lift_x (s : ℝ) (p : Axis) :
    T.liftDual G s p G.F.ex = unitFn T.U s * p G.F.ex / unitFn T.V s := by
  simp [liftDual,div_eq_inv_mul]

lemma lift_y (s : ℝ) (p : Axis) : T.liftDual G s p G.F.ey = p G.F.ey := by
  simp [liftDual,(unit_pos T.V s).ne']

lemma lift_z (s : ℝ) (p : Axis) : T.liftDual G s p G.F.ez = p G.F.ez := by
  simp [liftDual,(unit_pos T.V s).ne']

end Gauge

namespace Fits
variable (h : G.Fits T o)
include h

lemma lift_bound (p : ℝ → Axis)
    (hx : along tiny (fun s => p s G.F.ex) ≲ₐ T.S/T.R)
    (hb : ∀ v, along tiny (fun s => p s v) ≲ₐ 1) :
    mag tiny (fun s => T.liftDual G s (p s)) ≲ₐ 1 := by
  apply G.F.axis_bound
  · simp only [Gauge.lift_x,along_div,along_mul,h.up,h.vp]
    rcases h.shape with he|⟨he,hv⟩
    · rw [he,mul_div_cancel_left₀ _ h.upos.ne']
      exact hb _
    rw [he,hv]
    exact (by rw [mul_comm]; simpa only [div_mul_cancel₀ _ h.horizontal.pos.ne'] using hx.mul_right T.R :
      T.R * along tiny (fun s => p s G.F.ex) ≲ₐ T.S).ratio_bound h.lateral.pos.ne'
  · simp only [Gauge.lift_y]
    exact hb _
  simp only [Gauge.lift_z]
  exact hb _

lemma dual_norm (i : Fin n) (hu : Inside u) :
    mag tiny (fun s => ((T.site G i u).B s).p) ≲ₐ 1 :=
  h.lift_bound (G.p i u) (h.px i hu) (h.p_bound i hu)

lemma parameter (i : Fin n) (hu : Inside u) :
    mag tiny (fun s => ((T.site G i u).B s).dp) ≲ₐ 1 := by
  have he : (fun s => ((T.site G i u).B s).dp) =ᶠ[tiny]
      (fun s => T.liftDual G s (eulerP (G.A i) (s,u s))) := by
    filter_upwards [h.moving i hu] with s hs
    change delta ((G.A i).linear _ _ _).p ((T.seg G i).weight s) (s,u s) = _
    rw [T.weight,Sheet.linear_delta hs.dual]
    rfl
  rw [mag_eq he]
  exact h.lift_bound _ (h.dpx i hu) (h.dp_bound i hu)

lemma first_dual (i : Fin n) (hu : Inside u) :
    (T.site G i u).P = T.U * G.px i u / T.V := by
  rw [← h.up,← h.vp]
  apply along_eq.mpr
  filter_upwards [h.axes i hu] with s hs
  rw [Point.P,Point.val,hs.1]
  exact T.lift_x G s _

lemma tangent_pair (i : Fin n) (hu : Inside u) :
    (T.site G i u).pJ = G.pJ i u / T.V := by
  rw [← h.vp]
  apply along_eq.mpr
  filter_upwards [h.axes i hu] with s hs
  rw [hs.2,T.dual_eq,Gauge.liftDual]
  change (unitFn T.V s)⁻¹ * G.p i u s ((G.F.stretch T.U T.V s).symm
    (G.F.stretch T.U T.V s (G.J i u s))) = G.p i u s (G.J i u s) / unitFn T.V s
  rw [ContinuousLinearEquiv.symm_apply_apply,div_eq_inv_mul]

end Fits
end Transport.FlowWord

end STLC3
