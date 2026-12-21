/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ComponentRegular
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


def Row.edge (rev : Bool) : Row → ℝ → ℝ := if rev then Row.east else Row.west

lemma SectionAt.inside (h : SectionAt R b t) (hs : side rev x)
    (hx : |x| ≤ |Row.edge rev R t|) : R.A t+x ∈ R.band t := by
  have ha := R.enclosed h.arc
  change R.inBand (R.place (t,x))
  rw [Row.inBand_iff]
  cases rev
  · change x ≤ 0 at hs
    change |x| ≤ |R.west t| at hx
    rw [abs_of_nonpos hs,abs_of_nonpos ha.1,neg_le_neg_iff] at hx
    exact ⟨hx,hs.trans ha.2.1⟩
  change 0 ≤ x at hs
  change |x| ≤ |R.east t| at hx
  rw [abs_of_nonneg hs,abs_of_nonneg ha.2.1] at hx
  exact ⟨ha.1.trans hs,hx⟩

structure Channel (V : Ultrafilter β) (D : β → Row) (b : ℝ) : Prop where
  drive : Driving V D
  slices : Slices V D b
  west : Stable V (view D Row.west)
  east : Stable V (view D Row.east)

namespace Channel
variable (H : Channel V D b)
include H

lemma edge (rev : Bool) : Stable V (view D (Row.edge rev)) := by
  cases rev
  · exact H.west
  exact H.east

theorem room (hγ : 0 < γ)
    (hg : ∀ᶠ i in V, γ*(D i).L 0 ≤ |Row.edge rev (D i) 0|) :
    Room V D rev := by
  refine ⟨γ/2,1/4,half_pos hγ,by norm_num,?_⟩
  filter_upwards [(H.edge rev).comparable,H.slices.sectionAt,H.drive.margin,
    tendsto_fst.eventually hg] with z he hs hm hh x hx h'
  have h₁ : |x| ≤ |Row.edge rev (D z.1) z.2| :=
    hx.trans (le_trans (by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hh (by norm_num)) he.1)
  have h₂ := hs.safe _ (hs.inside h' h₁)
  apply le_trans _ h₂
  linarith only [hm.1]

lemma narrow (hn : ¬ Room V D rev) (hL : ∀ᶠ i in V, 0 < (D i).L 0) :
    Tendsto (fun i => Row.edge rev (D i) 0 / (D i).L 0) (V : Filter β) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : ¬ ∀ᶠ i in V, ε*(D i).L 0 ≤ |Row.edge rev (D i) 0| :=
    fun h => hn (H.room hε h)
  filter_upwards [Ultrafilter.eventually_not.mpr he,hL] with i hi hl
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hl,div_lt_iff₀ hl]
  exact lt_of_not_ge hi

theorem corridor (hn : ¬ Room V D false) (he : ¬ Room V D true) :
    Corridor V D := by
  have hL := H.drive.advances hn
  refine ⟨H.drive.region,H.slices.sectionAt.mono fun _ h => h.arc,?_,H.west,H.east,
    H.drive.travel,hL,?_⟩
  · filter_upwards [H.slices.sectionAt] with z hz x hx
    exact (half_pos hz.positive).le.trans (hz.safe x hx)
  have hh := (H.narrow he hL).sub (H.narrow hn hL)
  rw [sub_zero] at hh
  apply hh.congr'
  exact Eventually.of_forall fun i => by
    simp only [Row.edge,ite_true,Bool.false_eq_true,ite_false,Row.east,Row.west,Row.width,
      ← sub_div,sub_sub_sub_cancel_right]

end Channel
end Comparison
end STLC3
