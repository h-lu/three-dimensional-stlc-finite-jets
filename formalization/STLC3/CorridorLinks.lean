/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CorridorWalls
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


lemma Walls.shrink {b : ℝ} (A : Walls R δ k) (hb : b ≤ δ) : Walls R b k :=
  ⟨A.positive,fun p h => A.inner p (h.trans_le hb),fun p h => A.west p (h.trans_le hb),
   fun p h => A.east p (h.trans_le hb),fun p h => A.lower p (h.trans_le hb)⟩

lemma Links.enlarge {b : ℝ} (h : Links R η b τ p) (hb : b ≤ δ) : Links R η δ τ p := by
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := h
  exact ⟨⟨s,hs.mono (R.zone_mono hb) le_rfl le_rfl le_rfl le_rfl⟩,
    ⟨t,ht.mono (R.zone_mono hb) le_rfl le_rfl le_rfl le_rfl⟩⟩

namespace Corridor
variable (H : Corridor V D)
include H

lemma short (hw : 0 < w) : ∀ᶠ z in box V Pair, (D z.1).inBand ((D z.1).place z.2) →
    |z.2.2| < ((D z.1).L 0/4)*w := by
  have hi := relative_bound (C := 1) H.span (tendsto_fst.eventually H.positive)
    (div_pos hw (by norm_num : (0:ℝ) < 4))
  filter_upwards [(first_limit V).eventually hi,(first_limit V).eventually H.arc] with z hh ha hp
  apply ((D z.1).width_bound ha hp).trans_lt
  apply lt_of_le_of_lt (le_abs_self _)
  simpa only [one_mul,div_mul_eq_mul_div,mul_comm w] using hh

theorem links (hη : 0 < η) (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ δ ∧ ∀ᶠ i in V, ∀ q ∈ (D i).zone d,
      (D i).inBand q → Links (D i) η δ τ q := by
  obtain ⟨r,hr,hw⟩ := H.walls
  obtain ⟨ρ,hρ,hc⟩ := H.region.cruise (lt_min hr hδ)
  let w := min (ρ/2) τ
  have hw₀ : 0 < w := lt_min (half_pos hρ) hτ
  have hw₁ : w < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  obtain ⟨b,hb,hs⟩ := box_bound (H.short hw₀)
  let d := min δ (min ρ (min b τ))
  refine ⟨d,lt_min hδ (lt_min hρ (lt_min hb hτ)),min_le_left _ _,?_⟩
  filter_upwards [hw,hc,hs] with i hA hc hs q hq hp
  let R := D i
  let p := R.relative q
  have he : R.place p = q := R.place_relative q
  have hi : R.inBand (R.place p) := he.symm ▸ hp
  have hh : ‖p‖ < d := R.relative_zone hq
  have hz := (lt_min_iff.mp hh).2
  obtain ⟨ha,hb'⟩ := lt_min_iff.mp hz
  obtain ⟨hb'',ht⟩ := lt_min_iff.mp hb'
  obtain ⟨r₀,h⟩ := hc p ha
  have hm : |p.2| ≤ τ := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at ht
    exact (max_lt_iff.mp ht).2.le
  have hl := h.links (hA.shrink (min_le_left _ _)) hη.le ⟨hw₀,hw₁⟩
    (min_le_right _ _) hi (hs p hb'' hi) hm
  rw [← he]
  exact hl.enlarge (min_le_right _ _)

end Corridor
end Comparison
end STLC3
