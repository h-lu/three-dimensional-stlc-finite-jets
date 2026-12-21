/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GroupComparison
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

lemma height_control : ∃ δ : Value tiny, δ ≪ₐ β ∧
    ∀ i u, Inside u → G.z i u ≲ₐ S + |δ| := by
  obtain ⟨a,δ,hδ,hz⟩ := h.start
  have hl := first h.spos.le (abs_nonneg δ)
  have hm := h.ssolid.trans hl
  obtain ⟨i,w,hw,hi⟩ := h.highest a G.F.Z
  let Z := G.z i (fun _ => w)
  suffices hb : Z ≲ₐ S + |δ| from
    ⟨δ,hδ,fun j _ hu => real_strip ((h.trace G.F.Z).analytic j) hm
      (fun t ht => (hi j t ht).trans hb) hu⟩
  by_contra hn
  have hs := hl.faint (smaller hn)
  have hZ := h.ssolid.trans hs.weak
  have hd : Z - G.z a 0 ≪ₐ Z := by
    apply h.travel G.F.Z hZ _ i a (fixed_inside hw) left_in
    intro j t ht
    obtain ⟨u,hu,he⟩ := h.duration_alt j
    have hg : G.z j u ≲ₐ Z :=
      real_strip ((h.trace G.F.Z).analytic j) hZ (hi j) hu
    apply weighted_three_small (h.side j (fixed_inside ht) (h.order (G.l j)).components.2)
    · exact he.take_faint hs (Faint.abs_left.mpr (((h.length j).bounded _).trans hg))
    · exact ((h.length j).bounded _).trans ((h.ysize j _ (fixed_inside ht)).1.trans hs.weak)
    exact ((h.length j).bounded _).trans (hi j t ht)
  exact hn (hd.reverse.close.2.trans hz)

lemma charge_scale (i : Fin n) (hd : H ≲ₐ 1)
    (ho : H * AxisChoice.size (o (G.l i)) R ≲ₐ S)
    (hx : H * G.vx i 0 (G.l i) ≲ₐ R) : H * G.charge ≲ₐ S := by
  by_contra hn
  have hs := smaller hn
  have hH : H ≠ 0 := fun he => hn (by rw [he,zero_mul]; exact no_size _)
  obtain ⟨δ,hδ,hz⟩ := h.height_control
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have ht : H * G.z i 0 ≪ₐ H * G.charge := by
    have h₁ := (hz i _ left_in).mul_left H
    rw [mul_add] at h₁
    exact h₁.take_faint ((hd.bounded _).faint hs)
      (by simpa only [Faint,abs_mul,abs_abs] using (hδ.trans h.base).mul_left H)
  have hv : H * G.vy i 0 (G.l i) ≪ₐ H * G.charge :=
    weighted_three_small (h.side i left_in (h.order (G.l i)).components.1)
      (ho.faint hs) ((hd.unit_mul (h.ysize i _ left_in).1).faint hs) ht
  have hj : G.jy i 0 ≪ₐ H * G.charge :=
    ((h.column_upper i h₀ _).trans (h.ysize i _ left_in).1).faint hs
  have ha : H * G.sweep i 0 ≪ₐ G.x i 0 * (H * G.charge) := by
    rw [sweep_eq,mul_sub,mul_left_comm H,mul_left_comm H (G.jy i 0)]
    exact ((h.column_upper i h₀ G.F.X₁).mul_faint hv).sub
      (by rw [mul_comm (G.jy i 0)]; exact (hx.trans (h.xsize i _ left_in).2).mul_faint hj)
  have hc := (h.crossing i _ left_in).mul_left H
  rw [mul_left_comm] at hc
  exact ha.not_ge (mul_ne_zero (h.x_ne i left_in) (mul_ne_zero hH h.price.ne')) hc

end Comparable
end Transport.FlowWord

end STLC3
