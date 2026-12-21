/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GaugeDerivative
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

lemma direction_two {x : State} {E : Field} {F : Frame}
    (he : E =ᶠ[𝓝 x] (fun _ => F.ex)) (hw : AnalyticAt ℝ W x) :
    Transport.hessian W x F.ex F.ex = ad E W 2 x := by
  have he' : slopeField W F.ex =ᶠ[𝓝 x] ad E W 1 := by
    filter_upwards [he.eventuallyEq_nhds] with y hy
    simpa only [ad_zero] using! direction hy W 0
  rw [← slope_hessian hw,he'.fderiv_eq]
  exact direction he W 1

namespace Fits
variable (h : G.Fits T o)
include h

lemma curve_axis (i : Fin n) (hu : Inside u) :
    mag tiny (fun s => (T.seg G i).curve u s G.F.ex G.F.ex) ≲ₐ 1 := by
  have he : (fun s => (T.seg G i).curve u s G.F.ex G.F.ex) =ᶠ[tiny]
      (fun s => (T.probe G i u (G.l i) 1 s).D G.F.ex) := by
    filter_upwards [h.curve_eq i hu,h.field_next i hu (G.l i) 1,
      h.field_value i hu (G.l i) 2,h.moving i hu,
      (h.limit i hu).eventually h.axis.eventuallyEq_nhds] with s hs ht hv ha hb
    rw [hs,ht,hv,Frame.return_ex]
    simp only [map_smul,smul_apply,smul_smul,direction_two hb ha.field,pow_two,value]
    congr 1
    ring
  rw [mag_eq he]
  exact h.field_axis _ hu _ _

lemma symmetric_curve (i : Fin n) (hu : Inside u) (x y : State) :
    (fun s => (T.seg G i).curve u s x y) =ᶠ[tiny]
      (fun s => (T.seg G i).curve u s y x) := by
  filter_upwards [h.moving i hu] with s hs
  have ha := units_analytic (G.F.stretch T.U T.V s) (T.clock (G.l i) s) hs.field
  exact ((ha.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)).eq x y

lemma curve_bound (i : Fin n) (hu : Inside u) : mag tiny ((T.seg G i).curve u) ≲ₐ 1 := by
  have hy := h.curve_side i hu (G.F.return_ey T.U T.V)
  have hz := h.curve_side i hu (G.F.return_ez T.U T.V)
  apply G.F.map_bound
  · apply G.F.map_bound
    · exact h.curve_axis i hu
    · rw [mag_eq (h.symmetric_curve i hu G.F.ex G.F.ey)]
      exact hy _
    rw [mag_eq (h.symmetric_curve i hu G.F.ex G.F.ez)]
    exact hz _
  · exact G.F.map_bound (hy _) (hy _) (hy _)
  exact G.F.map_bound (hz _) (hz _) (hz _)

end Fits
end Transport.FlowWord

end STLC3
