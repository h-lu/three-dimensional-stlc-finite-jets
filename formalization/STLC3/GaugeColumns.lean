/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GaugeJets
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

lemma scaled_vector {f : ℝ → State} {a : ℝ → ℝ} (ha : along tiny a ≲ₐ M*T.V)
    (hf : mag tiny f ≲ₐ 1) : mag tiny (fun s => a s • G.F.stretch T.U T.V s (f s)) ≲ₐ M := by
  have hx := (ha.trans (h.width.mul_left M)).div h.upos.ne'
  have hy := ha.div h.vpos.ne'
  apply G.F.vector_bound <;>
    simp only [map_smul,smul_eq_mul,Frame.stretch_x,Frame.stretch_y,Frame.stretch_z,
      along_mul,along_div,h.up,h.vp,← mul_div_assoc]
  · rw [← div_mul_eq_mul_div]
    exact hx.mul_bound (fixed_row _ hf)
  · rw [← div_mul_eq_mul_div]
    exact hy.mul_bound (fixed_row _ hf)
  rw [← div_mul_eq_mul_div]
  exact hy.mul_bound (fixed_row _ hf)

lemma power_bound (k : ℕ) : T.U^k ≲ₐ 1 := by
  simpa only [one_pow] using h.upper.pow k

lemma field_side (i : Fin n) (hu : Inside u) (b : κ) (k : ℕ) {v : State}
    (hv : ∀ s, (G.F.stretch T.U T.V s).symm v = unitFn T.V s • v) :
    mag tiny (fun s => (T.probe G i u b k s).D v) ≲ₐ T.d b := by
  let A := fun s => fderiv ℝ (ad (G.Y T.e) (G.Y b) k) (G.q i u s)
  let a := fun s => (unitFn T.U s ^ k * T.clock b s) * unitFn T.V s
  have he : (fun s => (T.probe G i u b k s).D v) =ᶠ[tiny]
      (fun s => a s • G.F.stretch T.U T.V s (A s v)) := by
    filter_upwards [h.field_slope i hu b k] with s hs
    rw [hs,hv,map_smul,map_smul,smul_smul]
  rw [mag_eq he]
  apply h.scaled_vector _ (mag_eval (h.derivative_size i hu b k) (mag_const v))
  simp only [a,along_mul,along_pow,h.up,h.vp,h.clock]
  exact ((h.power_bound k).bounded _).mul_right _

lemma field_axis (i : Fin n) (hu : Inside u) (b : κ) (k : ℕ) :
    mag tiny (fun s => (T.probe G i u b k s).D G.F.ex) ≲ₐ 1 := by
  let W := ad (G.Y T.e) (G.Y b) (k+1)
  let a := fun s => unitFn T.U s ^ (k+1) * T.clock b s
  have he : (fun s => (T.probe G i u b k s).D G.F.ex) =ᶠ[tiny]
      (fun s => a s • G.F.stretch T.U T.V s (G.value i u W s)) := by
    filter_upwards [h.field_next i hu b k,h.field_value i hu b (k+1)] with s hs ht
    exact hs.trans ht
  rw [mag_eq he]
  have ha : along tiny a ≲ₐ T.U := by
    simp only [a,along_mul,along_pow,h.up,h.clock,pow_succ]
    exact ((h.power_bound k).bounded _).mul_bound (h.dsmall b)
  have hw : AnalyticAt ℝ W 0 := ad_analytic (h.field _) (h.field _) _
  rcases h.shape with h₁|⟨hx,hy⟩
  · exact h.scaled_vector (by rw [one_mul,h₁]; exact ha)
      (mag_limit (hw.continuousAt.tendsto.comp (h.limit i hu)))
  apply G.F.vector_bound
  · simp only [map_smul,smul_eq_mul,Frame.stretch_x,along_mul,along_div,h.up,← mul_div_assoc]
    exact (ha.mul_bound (h.analytic_reading hw i hu _)).ratio_bound h.upos.ne'
  · simp only [a,map_smul,smul_eq_mul,Frame.stretch_y,along_mul,along_pow,along_div,h.up,h.vp,
      h.clock,← mul_div_assoc]
    rw [hx,hy,mul_comm _ (T.d b),mul_assoc]
    exact (h.jets i hu (h.order b).components.1 (k+1)).ratio_bound h.lateral.pos.ne'
  simp only [a,map_smul,smul_eq_mul,Frame.stretch_z,along_mul,along_pow,along_div,h.up,h.vp,
    h.clock,← mul_div_assoc]
  rw [hx,hy,mul_comm _ (T.d b),mul_assoc]
  exact (h.jets i hu (h.order b).components.2 (k+1)).ratio_bound h.lateral.pos.ne'

end Fits
end Transport.FlowWord

end STLC3
