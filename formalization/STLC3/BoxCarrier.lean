/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BoxUniform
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

namespace Fast
variable (h : G.Fast e o)
include h

lemma axis_lower (i : Fin n) (hu : Inside u) (b : κ) :
    AxisChoice.size (o b) (G.x i u) ≲ₐ
      along tiny (fun s => G.F.Y₁ (G.Y b (G.F.X₁ (G.q i u s) • G.F.ex))) := by
  have he := h.order b
  cases ho : o b with
  | none => rw [AxisChoice.size_none]; exact no_size _
  | some k =>
    rw [ho] at he
    obtain ⟨c,_,hc,hf,_⟩ := he
    exact eval_unit hf hc (h.coord_limit i hu G.F.X₁)

lemma height_paid_small (p : G.Sizes o R S) (hd : M ≪ₐ 1) (hc : M*G.charge ≲ₐ S)
    (i : Fin n) (hu : Inside u) : M * G.z i u ≪ₐ S := by
  obtain ⟨δ,hδ,hz⟩ := h.height_bound p
  have he := (hz i _ hu).mul_left M
  rw [mul_add] at he
  exact he.take_faint (hd.bounded _) (by
    simpa only [Faint,abs_mul,abs_abs] using (hδ.mul_left M).trans hc)

lemma axis_paid_small (p : G.Sizes o R S) (hd : M ≪ₐ 1) (hc : M*G.charge ≲ₐ S)
    (i : Fin n) (hu : Inside u) (hy : M * G.vy i u b ≪ₐ S) :
    M * AxisChoice.size (o b) (G.x i u) ≪ₐ S := by
  have he := (h.off i hu G.F.Y₁ (h.field b)).mul_left M
  rw [mul_add,mul_sub] at he
  have hh : M*G.y i u ≪ₐ S := (hd.bounded _).trans (p.lateral.upper _ _ hu)
  have hz := h.height_paid_small p hd hc i hu
  have ht := he.take_faint (by simpa only [Faint,abs_mul,abs_abs] using hh)
    (by simpa only [Faint,abs_mul,abs_abs] using hz)
  have hg := hy.sub ht
  rw [vy,sub_sub_cancel] at hg
  exact ((h.axis_lower i hu b).mul_left M).faint hg

end Fast

variable {T : Gauge κ}
namespace LocalBox
variable (h : G.LocalBox T o)
include h

lemma carrier_small (i : Fin n) (hu : Inside u) (hb : G.Y b 0 = 0)
    (ha : T.speed G i u b ≪ₐ 1) : 1 ≲ₐ T.d b := by
  by_contra hn
  have hd := smaller hn
  have he := h.axis_paid_small h.toSizes hd (h.payments b) i hu
    (h.lateral_small i hu hb hd ha)
  have hg := (AxisChoice.size_bound (o b) (h.x_lower i hu)).mul_left (T.d b)
  rcases h.factors.sharp b with hh|hh
  · rw [hh,slow_base hb] at hn
    exact hn (same _)
  exact (hg.faint he).not_ge h.lateral.pos.ne' (by rw [hh])

lemma area_small (i : Fin n) (hu : Inside u) (ha : T.speed G i u (G.l i) ≪ₐ 1) :
    T.d (G.l i) * G.sweep i u ≪ₐ T.R * T.S := by
  have he := (h.lower_area i hu).faint ha
  rw [h.uscale,div_mul_div_comm] at he
  simpa only [one_mul] using he.from_ratio (mul_pos h.horizontal.pos h.lateral.pos).ne'

lemma fast_major (i : Fin n) (hu : Inside u) (hb : G.Y (G.l i) 0 ≠ 0) :
    1 ≲ₐ T.speed G i u (G.l i) := by
  by_contra hn
  have he := h.area_small i hu (smaller hn)
  have ha := h.area i _ hu hb
  apply he.not_ge (mul_pos h.horizontal.pos h.lateral.pos).ne'
  rcases h.factors.sharp (G.l i) with hh|hh
  · rw [hh,fast_base hb]
    exact ((h.y_lower i hu).trans ((left_abs _ _).trans ha)).mul_left _
  have ht := (h.x_lower i hu).mul (AxisChoice.size_bound (o (G.l i)) (h.x_lower i hu))
  have hw := (ht.trans ((right_abs _ _).trans ha)).mul_left (T.d (G.l i))
  rw [mul_left_comm,hh] at hw
  exact hw

end LocalBox
end Transport.FlowWord

end STLC3
