/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WestWall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation
variable {α β : Type} {U : Ultrafilter α} {V : Ultrafilter β}
    {x y z s t c d m : ℝ}
    {i : α} {r : β} {T : β → Track} {Y : α × β → Track}

variable {D : β → Row} {R : Row} {δ η ρ τ C w b k : ℝ}
    {p q : Pair} {r₀ : ℝ → Pair}


def Links (R : Row) (η δ τ : ℝ) (q : Pair) :=
  (∃ t, Step R plain (R.zone δ) η 1 τ 0 (R.onArc t) q) ∧
  (∃ t, Step R plain (R.zone δ) η 1 τ 0 q (R.onArc t))

lemma Row.arc_of_zero (R : Row) (hp : p.2 = 0) : R.place p = R.onArc p.1 := by
  simp [Row.place,hp,Row.onArc]

namespace Cruise
variable (h : Cruise R p ρ δ r₀) (A : Walls R δ k)
include h A

lemma links (hη : 0 ≤ η) (hw : w ∈ Ioo 0 ρ) (hτ : w ≤ τ)
    (hp : R.inBand (R.place p)) (hx : |p.2| < k*w) (ht : |p.2| ≤ τ) :
    Links R η δ τ (R.place p) := by
  have h₀ : |(0:ℝ)| < ρ := by simpa using hw.1.trans hw.2
  have hb := h.small 0 h₀
  rw [h.start,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff] at hb
  have h₁ := (abs_le.mp ht).1
  have hn : |(0:ℝ)| < δ := by simpa using (abs_nonneg _).trans_lt hb.1
  constructor
  · rcases le_or_gt 0 p.2 with hp'|hp'
    · refine ⟨p.1,?_⟩
      simpa only [Row.place_zero,Prod.mk.eta] using horizontal_step R η le_rfl hb.1 hn hb.2
        hp' (by rw [sub_zero]; exact (abs_le.mp ht).2)
    obtain ⟨u,hu,hz,hL⟩ := h.west A hw hp hp' (by rw [abs_of_neg hp'] at hx; exact hx)
    have hu' : |-u| < ρ := by rw [abs_neg,abs_of_pos hu.1]; exact hu.2.trans_lt hw.2
    have he := h.segment (m := 0) hη zero_le_one hu' h₀ (neg_neg_of_pos hu.1)
      (by simpa using hu.2.trans hτ) (fun s hs =>
        ⟨hL s hs,mul_nonneg (sub_nonneg.mpr (neg_nonpos.mpr hu.1.le)) (hL s hs)⟩)
    rw [h.start,R.arc_of_zero hz] at he
    exact ⟨_,he⟩
  · rcases le_or_gt p.2 0 with hp'|hp'
    · refine ⟨p.1,?_⟩
      simpa only [Row.place_zero,Prod.mk.eta] using horizontal_step R η le_rfl hb.1 hb.2 hn
        hp' (by linarith)
    obtain ⟨u,hu,hz,hL⟩ := h.east A hw hp hp' ((le_abs_self _).trans_lt hx)
    have hu' : |u| < ρ := by rw [abs_of_pos hu.1]; exact hu.2.trans_lt hw.2
    have he := h.segment (m := 0) hη zero_le_one h₀ hu' hu.1
      (by simpa using hu.2.trans hτ) (fun s hs =>
        ⟨hL s hs,mul_nonneg (sub_nonneg.mpr hu.1.le) (hL s hs)⟩)
    rw [h.start,R.arc_of_zero hz] at he
    exact ⟨_,he⟩

end Cruise
end Comparison
end STLC3
