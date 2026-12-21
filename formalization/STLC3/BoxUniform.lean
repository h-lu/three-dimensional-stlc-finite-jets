/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BoxVelocity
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

namespace LocalBox
variable (h : G.LocalBox T o)
include h

lemma slope_product (i : Fin n) (hu : Inside u) (b : κ) :
    T.slope G i u b * G.jy i u = T.d b * G.vy i u b := by
  rw [h.slope_eq i hu,div_mul_cancel₀ _ (h.jy_ne i hu)]

lemma slope_change (i j : Fin n) (hu : Inside u) (hv : Inside v) (b : κ) :
    T.slope G i u b - T.slope G j v b ≪ₐ 1 := by
  have hj : G.jy j v - G.jy i u ≪ₐ T.S := h.fixed_columns h.lateral h.fixed j i hv hu
  have he := (h.vy_change i j hu hv b).add
    (((h.slope_bound j hv b).bounded _).faint hj)
  rw [mul_sub,← h.slope_product i hu,← h.slope_product j hv,mul_sub] at he
  apply Faint.cancel _ (h.jy_ne i hu)
  rw [one_mul,sub_mul]
  rw [sub_add_sub_cancel] at he
  exact he.trans (h.jy_unit i hu)

lemma speed_product (i : Fin n) (hu : Inside u) (b : κ) :
    T.speed G i u b * T.R = T.d b * G.vx i u b - G.jx i u * T.slope G i u b := by
  rw [h.speed_eq i hu,h.uscale,sub_mul,mul_right_comm _ (T.slope G i u b),
    div_mul_cancel₀ _ h.horizontal.pos.ne',div_mul_cancel₀ _ h.horizontal.pos.ne']

lemma speed_change (i j : Fin n) (hu : Inside u) (hv : Inside v) (b : κ) :
    T.speed G i u b - T.speed G j v b ≪ₐ 1 := by
  have hj : G.jx i u - G.jx j v ≪ₐ T.R := h.fixed_columns h.horizontal h.fixed_x i j hu hv
  have hs := hj.mul_bound (h.slope_bound i hu b)
  have ht := (h.jx j hv).mul_small (h.slope_change i j hu hv b)
  rw [sub_mul] at hs
  rw [mul_sub] at ht
  have hh := (h.vx_change i j hu hv b).sub (hs.step ht)
  rw [mul_sub] at hh
  apply Faint.cancel _ h.horizontal.pos.ne'
  rw [one_mul,sub_mul,h.speed_product i hu,h.speed_product j hv,sub_sub_sub_comm]
  exact hh

lemma first_small (i : Fin n) (hu : Inside u) (hb : G.Y b 0 = 0) (hd : T.d b ≪ₐ 1) :
    T.d b * G.vx i u b ≪ₐ T.R :=
  (hd.bounded _).trans ((h.slow_velocity i hu hb _).trans (h.horizontal.upper _ _ hu))

lemma lateral_small (i : Fin n) (hu : Inside u) (hb : G.Y b 0 = 0) (hd : T.d b ≪ₐ 1)
    (ha : T.speed G i u b ≪ₐ 1) : T.d b * G.vy i u b ≪ₐ T.S := by
  have he := ha.bounded T.R
  rw [h.speed_product i hu] at he
  have hv := (h.first_small i hu hb hd).sub he
  rw [sub_sub_cancel] at hv
  have hs := hv.trans (h.jx_lower i hu)
  rw [mul_comm] at hs
  have hn : T.slope G i u b ≪ₐ 1 :=
    Faint.cancel (by rw [one_mul]; exact hs)
      (fun hz => h.horizontal.pos.ne' ((hz ▸ h.jx_lower i hu : T.R ≲ₐ 0).zero))
  rw [← h.slope_product i hu]
  exact (hn.bounded _).trans (h.jy i hu)

end LocalBox
end Transport.FlowWord

end STLC3
