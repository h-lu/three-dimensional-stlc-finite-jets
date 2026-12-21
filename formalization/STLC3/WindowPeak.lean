/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowRoom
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

variable {M : Pattern} {d : β → ℝ}

variable {rev : Bool} {γ : ℝ}


def Row.peak (R : Row) (t : ℝ) := sSup {y | ∃ x ∈ R.band t, R.margin t x = y}

structure Peak (R : Row) (t : ℝ) : Prop where
  upper : ∀ x ∈ R.band t, R.margin t x ≤ R.peak t
  attains : ∃ x ∈ R.band t, R.margin t x = R.peak t

lemma RegularAt.peak (h : RegularAt R b t) (hs : SectionAt R b t) : Peak R t := by
  have hc : ContinuousOn (R.margin t) (R.band t) :=
    fun x hx => (h.margin (hs.limited x hx)).continuousWithinAt
  have he := (isCompact_Icc.image_of_continuousOn hc).isGreatest_sSup
    ((show (R.band t).Nonempty from ⟨_,hs.arc⟩).image _)
  exact ⟨fun x hx => he.2 (mem_image_of_mem _ hx),he.1⟩

lemma Peak.centre (hp : Peak R t) (ha : R.A t ∈ R.band t) :
    R.d t ≤ R.peak t := hp.upper _ ha

lemma Slices.peaks (h : Slices V D b) : ∀ᶠ z in box V ℝ, Peak (D z.1) z.2 := by
  filter_upwards [h.sectionAt,h.regular] with z hs hr
  exact hr.peak hs

lemma Corridor.width_small (h : Corridor V D) :
    Tendsto (view D Row.width) (box V ℝ) (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := h.region.L_bound
  refine scaled_small (a := fun _ => 1) (C := C)
    (f := view D Row.width) (g := fun z => (D z.1).width z.2/(D z.1).L 0) ?_ ?_ |>.congr'
      (Eventually.of_forall fun _ => div_one _)
  · simpa using h.span
  filter_upwards [tendsto_fst.eventually hc,tendsto_fst.eventually h.positive] with z hh hp
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (abs_nonneg _))
  rw [abs_div,mul_div_cancel₀ _ (abs_pos.mpr hp.ne').ne']
  exact le_rfl

structure ClosedBand (R : Row) (t : ℝ) : Prop where
  left : R.margin t (R.lo t) = R.d t / 2
  right : R.margin t (R.hi t) = R.d t / 2

lemma Slices.closed (h : Slices V D b) (hc : Corridor V D) :
    ∀ᶠ z in box V ℝ, ClosedBand (D z.1) z.2 := by
  filter_upwards [hc.width_small.eventually_lt_const h.positive,h.sectionAt] with z hw hs
  have he := (D z.1).enclosed hs.arc
  have hl : (D z.1).A z.2 - (D z.1).lo z.2 < b := by
    rw [← neg_sub]
    exact (neg_le_abs _).trans_lt (he.2.2.1.trans_lt hw)
  have hr := (le_abs_self _).trans_lt (he.2.2.2.trans_lt hw)
  exact ⟨hs.west.resolve_left hl.ne,hs.east.resolve_left hr.ne⟩

end Comparison
end STLC3
