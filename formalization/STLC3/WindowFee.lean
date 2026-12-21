/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.HoldingCore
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


def Row.setFee (R : Row) (c : ℝ) : Row := { R with fee := c }
def Row.price (R : Row) := 7/10 * R.peak 0
def Row.priced (R : Row) := R.setFee R.price

structure Valued (R : Row) (t : ℝ) : Prop where
  low : 2/3 * R.peak t < R.fee
  high : R.fee < R.peak t

lemma Slices.valued (h : Slices V D b) (hs : Stable V (view D Row.peak)) :
    ∀ᶠ z in box V ℝ, Valued (D z.1).priced z.2 := by
  have hp : ∀ᶠ i in V, 0 < (D i).peak 0 := by
    filter_upwards [(box_zero V ℝ).eventually h.peaks,
      (box_zero V ℝ).eventually h.sectionAt] with i hi ha
    exact ha.positive.trans_le (hi.centre ha.arc)
  have ht := (hs.normalized (hp.mono fun _ hi => hi.ne')).2
  have he := ht.eventually (Ioo_mem_nhds (by norm_num : (7/10:ℝ) < 1)
    (by norm_num : (1:ℝ) < 21/20))
  filter_upwards [he,tendsto_fst.eventually hp] with z he hp
  have hh : (D z.1).peak z.2 / (D z.1).peak 0 ∈ Ioo (7/10) (21/20) := he
  refine ⟨?_,(lt_div_iff₀ hp).mp hh.1⟩
  change 2/3*(D z.1).peak z.2 < 7/10*(D z.1).peak 0
  linarith only [(div_lt_iff₀ hp).mp hh.2]

lemma Valued.band (h : Valued R t) (hs : SectionAt R b t)
    (hp : Peak R t) (hc : ClosedBand R t) : Band R t := by
  have hd := hp.centre hs.arc
  have h₀ := hs.positive
  refine ⟨hs.arc,hs.safe,?_,?_,?_⟩
  · intro x hx
    exact (hp.upper _ hx).trans (by linarith [h.low])
  · rw [hc.left]
    linarith [h.low]
  rw [hc.right]
  linarith [h.low]

def Row.eligible (R : Row) (t : ℝ) :=
  Bracket (R.clockLine t) (R.verticalLine t) R.fee (deriv R.H t) (R.lo t) (R.hi t)

lemma Valued.eligible (h : Valued R t) (hs : SectionAt R b t) (hr : RegularAt R b t)
    (hp : Peak R t) (hc : ClosedBand R t) (hγ : 0 < γ)
    (he : ∀ x ∈ R.band t, γ * R.margin t x ≤ |R.clockLine t x|) :
    R.eligible t := by
  have hb := h.band hs hp hc
  have hf := (by norm_num : (0:ℝ) < 2/3)
  have hh := (mul_pos hf (hs.positive.trans_le (hp.centre hs.arc))).trans h.low
  refine ⟨fun x hx => hr.clock x (hs.limited x hx),fun x hx => hr.vertical x (hs.limited x hx),
    fun x hx => abs_pos.mp ((mul_pos hγ ((half_pos hs.positive).trans_le (hs.safe x hx))).trans_le
      (he x hx)),hb.left.trans ?_,hb.right.trans ?_,?_⟩
  · linarith
  · linarith
  obtain ⟨x,hx,he⟩ := hp.attains
  exact ⟨x,hx,h.high.trans_eq he.symm⟩

end Comparison
end STLC3
