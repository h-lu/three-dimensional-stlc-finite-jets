/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GaugeSpeed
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

lemma lower_area (i : Fin n) (hu : Inside u) :
    T.d (G.l i) / T.U * (G.sweep i u / T.S) ≲ₐ T.speed G i u (G.l i) := by
  rw [h.speed_det i hu,div_neg]
  apply Dominated.mul_left
  simpa only [Dominated,abs_neg] using
    (h.jy i hu).divisor_swap (h.jy_ne i hu) h.lateral.pos.ne' (G.sweep i u)

lemma lower_speed (i : Fin n) (hu : Inside u) :
    T.d (G.l i) / T.U * (G.x i u * G.charge / T.S) ≲ₐ T.speed G i u (G.l i) :=
  (((h.crossing i _ hu).divisor h.lateral.pos.ne').mul_left _).trans (h.lower_area i hu)

lemma scaled_second (i : Fin n) (hu : Inside u) (b : κ) (k : ℕ) :
    T.σ ^ k * (T.site G i u).b (T.probe G i u b k) ≲ₐ 1 := by
  rw [h.second_formula i hu,Gauge.σ,div_pow,← mul_div_assoc,← mul_assoc,← mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero k h.upos.ne'),mul_comm _ (T.d b),mul_assoc]
  exact ((h.jets i hu (h.order b).components.1 k).trans (h.jy_unit i hu)).ratio_bound
    (h.jy_ne i hu)

lemma slope_bound (i : Fin n) (hu : Inside u) (b : κ) : T.slope G i u b ≲ₐ 1 := by
  simpa only [pow_zero,one_mul] using! h.scaled_second i hu b 0

lemma speed_bound (i : Fin n) (hu : Inside u) (b : κ) : T.speed G i u b ≲ₐ 1 := by
  rw [h.speed_eq i hu b]
  exact ((h.speed_x i hu b).ratio_bound h.upos.ne').sub
    ((((h.jx i hu).trans h.r_bound).ratio_bound h.upos.ne').mul_bound (h.slope_bound i hu b))

lemma letter (i : Fin n) (hu : Inside u) (b : κ) :
    (T.site G i u).Letter (T.sample G i u b) :=
  ⟨h.speed_bound i hu b,h.slope_bound i hu b,h.derivative i hu b 0⟩

lemma probe_coordinates (i : Fin n) (hu : Inside u) (b : κ) (k : ℕ) :
    T.σ ^ k * (T.site G i u).a (T.probe G i u b (k+1)) ≲ₐ 1 ∧
    T.σ ^ k * (T.site G i u).b (T.probe G i u b (k+1)) ≲ₐ 1/T.σ := by
  have hy := h.scaled_second i hu b (k+1)
  rw [pow_succ,mul_right_comm] at hy
  have hb := hy.into_ratio h.σpos.ne'
  refine ⟨?_,hb⟩
  rw [h.first_formula i hu,mul_sub,mul_left_comm _ (G.jx i u/T.U)]
  apply Dominated.sub
  · rw [Gauge.σ,div_pow,pow_succ,← mul_div_assoc,← mul_assoc,← mul_assoc,
      ← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero k h.upos.ne')]
    rw [mul_right_comm _ T.U, mul_right_comm _ T.U, mul_div_cancel_right₀ _ h.upos.ne']
    have hr := h.horizontal.small.weak.pow k
    rw [one_pow] at hr
    exact (hr.mul_bound (h.dsmall b)).mul_bound
      (h.analytic_reading (ad_analytic (h.field _) (h.field _) _) i hu _)
  have hx : G.jx i u/T.U ≲ₐ T.σ := (h.jx i hu).divisor h.upos.ne'
  have ht := hx.mul hb
  rwa [mul_div_cancel₀ _ h.σpos.ne'] at ht

lemma bracket_rows (i : Fin n) (hu : Inside u) (b : κ) :
    (T.site G i u).πK (T.sample G i u b) ≲ₐ 1 ∧
    (T.site G i u).ψK (T.sample G i u b) ≲ₐ 1/T.σ := by
  simpa only [pow_zero,one_mul] using! h.probe_coordinates i hu b 0

end Fits
end Transport.FlowWord

end STLC3
