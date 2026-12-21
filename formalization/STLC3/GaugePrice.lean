/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ShiftedBudget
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

lemma S_small : T.S ≲ₐ T.V := by
  rcases h.shape with he|he
  · rw [he]
    exact (h.toFast.aspect h.toSizes).trans h.r_bound
  rw [he.2]

lemma price_first (i : Fin n) (g : (T.seg G i).Regular u) :
    (T.site G i u).P * (T.site G i u).π ≲ₐ 1 := by
  have hu := g.range.filter_mono tiny_le
  have he := (h.pi_bound i hu).mul_left (T.site G i u).P
  rw [mul_add,mul_one] at he
  apply he.take (h.core i g).bound
  apply Dominated.mul_abs
  rw [h.first_dual i hu]
  have ht := (h.px i hu).mul (h.jx i hu)
  rw [div_mul_cancel₀ _ h.horizontal.pos.ne'] at ht
  convert! ht.ratio_bound h.lateral.pos.ne' using 1
  field_simp [h.upos.ne',h.vpos.ne']

lemma price_second (i : Fin n) (hu : Inside u) :
    (T.site G i u).P * (T.site G i u).ψ ≲ₐ 1/(T.site G i u).σ := by
  rw [h.first_dual i hu,h.scale]
  apply ((h.psi_bound i hu).mul_left _).trans
  have ht := (h.px i hu).mul_left T.U
  have hh := ht.divisor h.lateral.pos.ne'
  convert! hh using 1
  · field_simp [h.vpos.ne']
  rw [Gauge.σ]
  field_simp [h.lateral.pos.ne']

lemma charge_second (hc : G.charge ≲ₐ T.S) (i : Fin n) (hu : Inside u) :
    (T.site G i u).ξ * (T.site G i u).ψ ≲ₐ 1 := by
  rw [h.price_eq]
  apply ((h.psi_bound i hu).mul_left _).trans
  rw [div_mul_div_cancel₀ h.vpos.ne']
  exact hc.ratio_bound h.lateral.pos.ne'

lemma charge_major (hc : G.charge ≲ₐ T.S) (i : Fin n) (hu : Inside u) :
    (T.site G i u).ξ * (T.site G i u).π ≲ₐ 1 := by
  rw [h.price_eq]
  have he := (h.pi_bound i hu).mul_left (G.charge/T.V)
  rw [mul_add,mul_one] at he
  apply he.take ((hc.trans h.S_small).ratio_bound h.vpos.ne')
  apply Dominated.mul_abs
  rw [mul_left_comm,div_mul_div_cancel₀ h.vpos.ne']
  exact (((h.jx i hu).trans h.r_bound).ratio_bound h.upos.ne').mul_bound
    (hc.ratio_bound h.lateral.pos.ne')

lemma charge_minor (i : Fin n) (hu : Inside u) (hd : 1 ≲ₐ T.d (G.l i))
    (hx : T.S * T.U / T.V ≲ₐ G.x i u) (hj : G.jx i u ≲ₐ G.x i u) :
    (T.site G i u).ξ * (T.site G i u).π ≲ₐ T.speed G i u (G.l i) := by
  rw [h.price_eq]
  have he := (h.pi_bound i hu).mul_left (G.charge/T.V)
  rw [mul_add,mul_one] at he
  have hh (x : Value tiny) (hhx : x ≲ₐ G.x i u) :=
    ((hd.divisor h.upos.ne').mul ((hhx.mul_right G.charge).divisor
      h.lateral.pos.ne')).trans (h.lower_speed i hu)
  apply he.take
  · convert! hh _ hx using 1
    field_simp [h.upos.ne',h.lateral.pos.ne']
  apply Dominated.mul_abs
  convert! hh _ hj using 1
  field_simp [h.vpos.ne']

end Fits
end Transport.FlowWord

end STLC3
