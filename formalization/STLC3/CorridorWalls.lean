/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CorridorScale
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


lemma Row.width_bound (R : Row) (h : R.A p.1 ∈ R.band p.1)
    (hp : R.inBand (R.place p)) : |p.2| ≤ R.width p.1 := by
  have hh := (R.inBand_iff p).mp hp
  have ha := R.enclosed h
  exact abs_le.mpr ⟨(abs_le.mp ha.2.2.1).1.trans hh.1,
    hh.2.trans (abs_le.mp ha.2.2.2).2⟩

namespace Corridor
variable (H : Corridor V D)
include H

lemma lower : ∀ᶠ z in box V Pair,
    let R := D z.1
    R.inBand (R.place z.2) → R.L 0/4 ≤ R.driveAt z.2 ∧ 0 ≤ R.marginAt z.2 := by
  obtain ⟨C,hC,hc⟩ := H.region.rates
  have hh := relative_bound (C := C) H.span (tendsto_fst.eventually H.positive)
    (by norm_num : (0:ℝ) < 1/4)
  have hl := first_limit V
  filter_upwards [hc,hl.eventually hh,hl.eventually H.arc,hl.eventually H.clear,
    hl.eventually (stable_drive H.travel H.positive)] with z hs hw ha hm ht
  intro R hp
  have h₀ : |z.2.2| ≤ |R.width z.2.1| := (R.width_bound ha hp).trans (le_abs_self _)
  have he : |R.driveAt z.2-R.L z.2.1| < 1/4*R.L 0 :=
    (hs.2.trans (mul_le_mul_of_nonneg_left h₀ hC.le)).trans_lt hw
  refine ⟨?_,hm _ hp⟩
  have h : R.L 0/2 ≤ R.L z.2.1 := ht.1
  linarith only [h,(abs_lt.mp he).1]

theorem walls : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in V, Walls (D i) δ ((D i).L 0/4) := by
  have hw := H.speed H.west (fun R _ h => (R.enclosed h).2.2.1)
  have he := H.speed H.east (fun R _ h => (R.enclosed h).2.2.2)
  obtain ⟨δ,hδ,hh⟩ := box_bound (H.lower.and (hw.and (he.and ((first_limit V).eventually H.arc))))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hh,H.positive] with i hi hp
  refine ⟨by positivity,?_,fun p hx => (hi p hx).2.1,fun p hx => (hi p hx).2.2.1,
    fun p hx => (hi p hx).1⟩
  intro p hx
  have ht := (D i).enclosed (hi p hx).2.2.2
  exact ⟨ht.1,ht.2.1⟩

end Corridor
end Comparison
end STLC3
