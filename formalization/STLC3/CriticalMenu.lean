/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialSearch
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
variable {B : Trial E} {b : ℝ}


def CriticalMenu (W : Field E) (s : Finset Pattern) :=
  plain ∈ s ∧ ∀ B : Trial E, Prepared tiny (B.row W) →
    ∃ M ∈ s, Outcome tiny (B.row W) M (Row.centreD ∘ B.row W)

/-- The finite set is chosen using only the ambient family. -/
theorem Field.critical_menu (W : Field E) :
    ∃ s : Finset Pattern, CriticalMenu W s := by
  classical
  let I := {B : Trial E // Prepared tiny (B.row W)}
  let G : I → Trial E := Subtype.val
  let P := fun (M : Pattern) (i : I) =>
    Outcome tiny ((G i).row W) M (Row.centreD ∘ (G i).row W)
  have h (u : Ultrafilter I) : ∃ M, ∀ᶠ i in u, P M i := by
    have hp : ∀ᶠ i in u, Prepared tiny ((G i).row W) := Eventually.of_forall fun i => i.property
    obtain ⟨p⟩ := (survey G).pivot (survey_admissible hp)
    exact p.results hp
  obtain ⟨s,hs⟩ := finite_witness h
  refine ⟨insert plain s,Finset.mem_insert_self _ _,?_⟩
  intro B hB
  obtain ⟨M,hm,he⟩ := hs ⟨B,hB⟩
  exact ⟨M,Finset.mem_insert_of_mem hm,he⟩

lemma CriticalMenu.select {S : Finset Pattern} (h : CriticalMenu W.extended S)
    (H : Channel tiny (slid (B.row W) s) b)
    (hw : Stable tiny (view (slid (B.row W) s) Row.width))
    (hp : Stable tiny (view (slid (B.row W) s) Row.peak)) :
    ∃ M ∈ S, Outcome tiny (slid (B.row W) s) M (Row.centreD ∘ slid (B.row W) s) := by
  rcases H.split hw hp with hh|hh
  · exact ⟨plain,h.1,hh.outcome⟩
  obtain ⟨M,hm,he⟩ := h.2 (B.charged W s) hh
  let D := slid (B.row W) s
  exact ⟨M,hm,he.replace (fun i => (D i).lo) (fun i => (D i).hi) (fun i => (D i).fee)⟩

end Comparison
end STLC3
