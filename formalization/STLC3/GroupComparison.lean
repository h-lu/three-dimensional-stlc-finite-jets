/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowDuration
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

/-- Magnitudes in a group on a common power scale. The base price β
can be much smaller than the charge of this group. -/
structure Comparable (G : FlowWord κ n) (e : κ) (o : κ → Option ℕ)
    (R S β : Value tiny) : Prop extends G.Fast e o where
  rpos : 0 < R
  spos : 0 < S
  xsize : ∀ i u, Inside u → G.x i u ≲ₐ R ∧ R ≲ₐ G.x i u
  ysize : ∀ i u, Inside u → G.y i u ≲ₐ S ∧ S ≲ₐ G.y i u
  base : β ≲ₐ G.charge
  start : ∃ i, ∃ δ : Value tiny, δ ≪ₐ β ∧ G.z i 0 ≲ₐ S + |δ|

namespace Comparable
variable (h : G.Comparable e o R S β)
include h

lemma rsmall : R ≪ₐ 1 := by
  obtain ⟨i,_⟩ := h.occurs e
  exact (h.xsize i _ left_in).2.faint (h.coord_small i left_in _)

lemma shape : S ≲ₐ R := by
  obtain ⟨i,_⟩ := h.occurs e
  exact (h.ysize i _ left_in).2.trans
    ((h.coord_bound i left_in _).trans (h.xsize i _ left_in).1)

lemma rsolid : Solid R := by
  obtain ⟨i,_⟩ := h.occurs e
  exact (real_solid (h.slice i (left_mem_Icc.mpr zero_le_one) G.F.X₁) (h.x_ne i left_in)).trans
    (h.xsize i _ left_in).1

lemma ssolid : Solid S := by
  obtain ⟨i,_⟩ := h.occurs e
  exact (real_solid (h.slice i (left_mem_Icc.mpr zero_le_one) G.F.Y₁) (h.y_ne i left_in)).trans
    (h.ysize i _ left_in).1

lemma side (i : Fin n) (hu : Inside u) (hb : Vanishes G.F (G.Y b) L (o b)) :
    G.fieldAt i u L (G.Y b) ≲ₐ |AxisChoice.size (o b) R| + (|G.y i u| + |G.z i u|) := by
  simpa only [pow_zero,one_mul,ad_zero] using
    h.transverse i hu hb (h.xsize i _ hu).1 h.rsmall.weak 0

lemma duration_bound (i : Fin n) (hu : Inside u) (hy : G.duration i * G.vy i u (G.l i) ≲ₐ S) :
    G.duration i * AxisChoice.size (o (G.l i)) R ≲ₐ S + |G.duration i * G.z i u| := by
  have he := (h.off i hu G.F.Y₁ (h.field (G.l i))).mul_left (G.duration i)
  rw [mul_add,mul_sub] at he
  have hs := first h.spos.le (abs_nonneg (G.duration i * G.z i u))
  have ht := he.take (((h.length i).weak.unit_mul (h.ysize i _ hu).1).mul_abs.trans hs)
    (Dominated.abs_right.mpr (same _) |>.mul_abs.trans (last h.spos.le (abs_nonneg _)))
  have hh := (hy.trans hs).sub ht
  rw [vy,sub_sub_cancel] at hh
  exact (((AxisChoice.size_bound _ (h.xsize i _ hu).2).trans
    (h.axis_lower i hu (G.l i))).mul_left _).trans hh

lemma duration_alt (i : Fin n) : ∃ u, Inside u ∧
    G.duration i * AxisChoice.size (o (G.l i)) R ≲ₐ S + |G.duration i * G.z i u| := by
  obtain ⟨u,hu,he⟩ := h.elapsed i G.F.Y₁
  refine ⟨u,hu,h.duration_bound i hu ?_⟩
  rw [vy,← he]
  exact (h.ysize i _ right_in).1.sub (h.ysize i _ left_in).1

end Comparable
end Transport.FlowWord

end STLC3
