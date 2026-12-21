/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ComparableHeight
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
variable {β : Value tiny} {d : κ → Value tiny}

namespace Comparable
variable (h : G.Comparable e o R S β)
include h
variable (p : G.TimeFactors o R S d)
include p

lemma speed_x (i : Fin n) (hu : Inside u) (b : κ) : d b * G.vx i u b ≲ₐ R := by
  by_cases hb : G.Y b 0 = 0
  · exact (p.upper h.rsmall.weak b).unit_mul
      ((h.slow_velocity i hu hb _).trans (h.xsize i _ hu).1)
  exact (p.fast hb).mul_bound (h.velocity i hu _ _)

lemma paid (b : κ) : d b * G.charge ≲ₐ S := by
  obtain ⟨i,rfl⟩ := h.occurs b
  exact h.charge_scale i (p.upper h.rsmall.weak _) (p.transverse h.rpos _)
    (h.speed_x p i left_in _)

lemma paid_height (i : Fin n) (hu : Inside u) (b : κ) : d b * G.z i u ≲ₐ S := by
  obtain ⟨δ,hδ,he⟩ := h.height_control
  have hh := (he i _ hu).mul_left (d b)
  rw [mul_add] at hh
  exact hh.take ((p.upper h.rsmall.weak b).bounded _)
    (((hδ.trans h.base).weak.mul_left _).mul_abs.trans (h.paid p b))

lemma tiny_height (i : Fin n) (hu : Inside u) (hb : d b ≪ₐ 1) : d b * G.z i u ≪ₐ S := by
  obtain ⟨δ,hδ,he⟩ := h.height_control
  have hh := (he i _ hu).mul_left (d b)
  rw [mul_add] at hh
  exact hh.take_faint (hb.bounded _) (by
    simpa only [Faint,abs_mul,abs_abs] using ((hδ.trans h.base).mul_left (d b)).trans (h.paid p b))

lemma scaled_side (i : Fin n) (hu : Inside u) (ht : Vanishes G.F (G.Y b) L (o b))
    (k : ℕ) : d b * (R^k * G.fieldAt i u L (ad (G.Y e) (G.Y b) k)) ≲ₐ S :=
  weighted_three (h.transverse i hu ht (h.xsize i _ hu).1 h.rsmall.weak k)
    (p.transverse h.rpos b) ((p.upper h.rsmall.weak b).unit_mul (h.ysize i _ hu).1)
    (h.paid_height p i hu b)

lemma duration (i : Fin n) : G.duration i ≲ₐ d (G.l i) := by
  rcases p.sharp (G.l i) with he|he
  · rw [he]
    by_cases hb : G.Y (G.l i) 0 = 0
    · rw [slow_base hb]; exact (h.length i).weak
    rw [fast_base hb]
    exact h.fast_duration i hb (h.xsize i _ left_in).1 (h.xsize i _ right_in).1
  by_cases ht : 1 ≲ₐ d (G.l i)
  · exact (h.length i).weak.trans ht
  obtain ⟨u,hu,hv⟩ := h.duration_alt i
  have hz := h.tiny_height p i hu (smaller ht)
  rw [← he] at hz
  rw [mul_comm,mul_comm (d (G.l i))] at hz
  have hn := hz.cancel (p.pos _).ne'
  apply Dominated.cancel _ (right_ne_zero_of_mul (he.trans_ne h.spos.ne'))
  rw [he]
  exact hv.absorb (Faint.abs_left.mpr (hn.mul_left _))

end Comparable
end Transport.FlowWord

end STLC3
