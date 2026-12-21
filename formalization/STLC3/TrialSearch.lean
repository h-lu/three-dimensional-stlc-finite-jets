/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialComponent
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Field E}
    {G : α → Trial E}


def survey (G : α → Trial E) : Search α E where
  p z := (G z.1).p z.2
  H i := (G i).H
  S i := (G i).slope
  L i := (G i).lo
  R i := (G i).hi
  parameter i := (G i).parameter
  height i := (G i).height
  slope i := (G i).slope_tame
  left i := (G i).left
  right i := (G i).right

lemma survey_admissible (h : ∀ᶠ i in U, Prepared tiny ((G i).row W)) :
    (survey G).admissible W U := by
  filter_upwards [h] with i hi
  obtain ⟨r,hr,hh⟩ := box_bound hi.eligible
  apply tower_iff.mpr
  filter_upwards [tiny_limit.norm.eventually_lt_const (by simpa using hr : ‖(0:ℝ)‖ < r)]
    with t ht
  exact hh.mono fun _ hi => hi t ht

namespace Search.Pivot
variable (P : (survey G).Pivot W U)

def tracks := P.track (fun i => (G i).A)

lemma row_eq (i : α × ℝ) :
    rows (sectionAt P.tracks i) = slid ((G i.1).row W) i.2 := rfl

lemma slope_eq : OnCurves (Centres U) tiny (fun z : Grid α × ℝ =>
    deriv (P.tracks z.1).H z.2 = localize (survey G).S z) := by
  exact Eventually.of_forall fun i => Eventually.of_forall fun z =>
    deriv_comp_const_add (fun t => (G i.1).H (t,z.1)) i.2 z.2

lemma closest : ∀ᶠ i in tower (Centres U) tiny,
    |(P.tracks i).gap| ≤ |(P.tracks i).H 0| := by
  filter_upwards [P.repr.closest] with i hi
  rw [tracks,P.track_gap]
  simpa only [track,localize,add_zero] using! hi

include P in
theorem results (h : ∀ᶠ i in U, Prepared tiny ((G i).row W)) :
    ∃ M : Pattern, ∀ᶠ i in U, Outcome tiny ((G i).row W) M (Row.centreD ∘ (G i).row W) := by
  have hp : ∀ᶠ j in Centres U, Prepared tiny (rows (sectionAt P.tracks j)) :=
    tower_iff.mpr (h.mono fun _ hi => tiny_limit.eventually hi.slide)
  have hs : ∀ᶠ j in Centres U, Selected tiny (sectionAt P.tracks j) :=
    P.best_curve (fun i => (G i).A) P.slope_eq
  obtain ⟨M,hm⟩ := (P.joint (fun i => (G i).A)).ready hp (P.panels _) P.closest hs
  refine ⟨M,?_⟩
  filter_upwards [h,tower_iff.mp hm] with i hi he
  exact hi.returning he

end Search.Pivot
end Comparison
end STLC3
