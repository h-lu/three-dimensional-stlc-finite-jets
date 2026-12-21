/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GaugeColumns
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

namespace Fits
variable (h : G.Fits T o)
include h

lemma derivative (i : Fin n) (hu : Inside u) (b : κ) (k : ℕ) :
    mag tiny (fun s => (T.probe G i u b k s).D) ≲ₐ 1 :=
  G.F.map_bound (h.field_axis i hu b k)
    ((h.field_side i hu b k (G.F.return_ey T.U T.V)).trans (h.dsmall b))
    ((h.field_side i hu b k (G.F.return_ez T.U T.V)).trans (h.dsmall b))

lemma vertical_derivative (i : Fin n) (hu : Inside u) (b : κ) (k : ℕ) :
    (T.site G i u).eD (T.probe G i u b k) ≲ₐ T.d b :=
  mag_clm (h.dual_norm i hu) (h.field_side i hu b k (G.F.return_ez T.U T.V))

lemma pulled (v : State) :
    mag tiny (fun s => (G.F.stretch T.U T.V s).symm v) ≲ₐ 1 := by
  change mag tiny (fun s => G.F.diag (unitFn T.U s) (unitFn T.V s) v) ≲ₐ 1
  apply G.F.vector_bound <;>
    simp only [Frame.diag_x,Frame.diag_y,Frame.diag_z,along_mul,h.up,h.vp,along_const]
  · exact h.upper.mul_bound (scalar_size ..)
  · exact (h.width.trans h.upper).mul_bound (scalar_size ..)
  exact (h.width.trans h.upper).mul_bound (scalar_size ..)

lemma curve_eq (i : Fin n) (hu : Inside u) :
    ∀ᶠ s in tiny, ∀ x y, (T.seg G i).curve u s x y =
      T.clock (G.l i) s • G.F.stretch T.U T.V s
        (Transport.hessian (G.Y (G.l i)) (G.q i u s)
          ((G.F.stretch T.U T.V s).symm x) ((G.F.stretch T.U T.V s).symm y)) := by
  filter_upwards [h.moving i hu] with s hs
  exact units_hessian hs.field _ _

lemma curve_side (i : Fin n) (hu : Inside u) {x : State}
    (hx : ∀ s, (G.F.stretch T.U T.V s).symm x = unitFn T.V s • x) (v : State) :
    mag tiny (fun s => (T.seg G i).curve u s x v) ≲ₐ 1 := by
  let H := fun s => Transport.hessian (G.Y (G.l i)) (G.q i u s)
  let a := fun s => T.clock (G.l i) s * unitFn T.V s
  have he : (fun s => (T.seg G i).curve u s x v) =ᶠ[tiny]
      (fun s => a s • G.F.stretch T.U T.V s (H s x ((G.F.stretch T.U T.V s).symm v))) := by
    filter_upwards [h.curve_eq i hu] with s hs
    rw [hs,hx,map_smul,smul_apply,map_smul,smul_smul]
  have ha : mag tiny H ≲ₐ 1 :=
    mag_limit ((h.field _).fderiv.fderiv.continuousAt.tendsto.comp (h.limit i hu))
  rw [mag_eq he]
  apply h.scaled_vector _ (mag_eval (mag_eval ha (mag_const x)) (h.pulled v))
  simp only [a,along_mul,h.clock,h.vp,one_mul]
  exact (h.dsmall _).bounded _

end Fits
end Transport.FlowWord

end STLC3
