/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GaugeRows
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

lemma second_formula (i : Fin n) (hu : Inside u) (b : κ) (k : ℕ) :
    (T.site G i u).b (T.probe G i u b k) =
      T.U^k * T.d b * G.fieldAt i u G.F.Y₁ (ad (G.Y T.e) (G.Y b) k) / G.jy i u := by
  simp only [Site.b,Point.b]
  rw [h.second_row i hu,← h.up,← h.clock b,← h.vp]
  apply along_eq.mpr
  filter_upwards [h.field_value i hu b k] with s hs
  change unitFn T.V s * G.F.Y₁ (T.probe G i u b k s).v / G.F.Y₁ (G.J i u s) =
    unitFn T.U s ^ k * T.clock b s * G.F.Y₁ (G.value i u (ad (G.Y T.e) (G.Y b) k) s) /
      G.F.Y₁ (G.J i u s)
  rw [hs,map_smul,smul_eq_mul,G.F.stretch_y,← mul_div_assoc,mul_div_cancel₀ _ (unit_pos T.V s).ne']

lemma first_formula (i : Fin n) (hu : Inside u) (b : κ) (k : ℕ) :
    (T.site G i u).a (T.probe G i u b k) =
      T.U^k * T.d b * G.fieldAt i u G.F.X₁ (ad (G.Y T.e) (G.Y b) k) / T.U -
        G.jx i u / T.U * (T.site G i u).b (T.probe G i u b k) := by
  simp only [Site.a,Point.a]
  rw [h.first_row i hu]
  congr 1
  rw [← h.up,← h.clock b]
  apply along_eq.mpr
  filter_upwards [h.field_value i hu b k] with s hs
  change G.F.X₁ (T.probe G i u b k s).v =
    unitFn T.U s ^ k * T.clock b s * G.F.X₁ (G.value i u (ad (G.Y T.e) (G.Y b) k) s) /
      unitFn T.U s
  rw [hs,map_smul,smul_eq_mul,G.F.stretch_x,← mul_div_assoc]

lemma slope_eq (i : Fin n) (hu : Inside u) (b : κ) :
    T.slope G i u b = T.d b * G.vy i u b / G.jy i u := by
  simpa only [pow_zero,one_mul,ad_zero] using! h.second_formula i hu b 0

lemma speed_eq (i : Fin n) (hu : Inside u) (b : κ) :
    T.speed G i u b = T.d b * G.vx i u b / T.U - G.jx i u / T.U * T.slope G i u b := by
  simpa only [pow_zero,one_mul,ad_zero] using! h.first_formula i hu b 0

lemma speed_det (i : Fin n) (hu : Inside u) :
    T.speed G i u (G.l i) = T.d (G.l i) / T.U * (G.sweep i u / -G.jy i u) := by
  rw [h.speed_eq i hu,h.slope_eq i hu,sweep_eq]
  field_simp [h.upos.ne',h.jy_ne i hu]
  ring

lemma moving_speed (i : Fin n) (hu : Inside u) : 0 < T.speed G i u (G.l i) := by
  rw [h.speed_det i hu]
  exact mul_pos (div_pos (h.dpos _) h.upos) (h.turned h.lateral h.fixed i hu)

end Fits
end Transport.FlowWord

end STLC3
