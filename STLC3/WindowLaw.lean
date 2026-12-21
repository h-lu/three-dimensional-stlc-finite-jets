/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialSlide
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


variable {S : Finset Pattern} {d : ℝ → ℝ}

lemma CriticalMenu.apply_slices (h : CriticalMenu W.extended S)
    (hv : Valid tiny (B.row W) d) (hs : Slices tiny (B.row W) b) :
    ∃ M ∈ S, Outcome tiny (B.row W) M d := by
  have hh : ∀ᶠ s in tiny, ∃ M : ↥S, Outcome tiny (slid (B.row W) s)
      M.val (Row.centreD ∘ slid (B.row W) s) := by
    filter_upwards [Trial.driving hv,tiny_limit.eventually hs.slide,stable_interval (B.west_tame W),
      stable_interval (B.east_tame W),stable_interval (B.width_tame W),
      stable_interval (B.peak_tame W)] with s hd ha hw he h₁ h₂
    have H : Channel tiny (slid (B.row W) s) b := ⟨hd.1,ha,hw,he⟩
    have hp : Stable tiny (view (slid (B.row W) s) Row.peak) := by
      have h' : view (slid (B.row W) s) Row.peak = atTime (watch (B.row W) Row.peak) s := by
        ext z
        simp only [view,slid,Row.peak,Row.slide_margin,atTime,watch]; rfl
      rwa [h']
    obtain ⟨M,hm,hM⟩ := h.select H h₁ hp
    exact ⟨⟨M,hm⟩,hM⟩
  obtain ⟨M,hM⟩ := Ultrafilter.eventually_exists_iff.mp hh
  refine ⟨M.val,M.property,Outcome.returning hv.positive ?_⟩
  filter_upwards [hM,Trial.driving hv] with s hs hd
  exact ⟨hs,1,one_pos,hd.2.mono fun i hi => by rw [one_mul]; exact hi⟩

theorem CriticalMenu.window (h : CriticalMenu W.extended S)
    (hv : Valid tiny (B.row W) d) : ∃ M ∈ S, Outcome tiny (B.row W) M d := by
  obtain ⟨b,hs,hb⟩ := hv.intervals
  obtain ⟨M,hm,he⟩ := h.apply_slices (B := B.component W b) hb hs
  let D := B.row W
  exact ⟨M,hm,he.replace (fun i => (D i).lo) (fun i => (D i).hi) (fun i => (D i).fee)⟩

/-- The comparison needed for insertion. The filter on radii is
fixed once and extends the right neighbourhood filter. All inputs
to the search are chosen after the finite family of profiles. -/
theorem Field.window (W : Field E) :
    ∃ S : Finset Pattern, plain ∈ S ∧ ∀ (B : Trial E) (d : ℝ → ℝ),
      Valid tiny (B.row W) d → ∃ M ∈ S, Outcome tiny (B.row W) M d := by
  obtain ⟨S,h⟩ := W.extended.critical_menu
  exact ⟨S,h.1,fun _ _ hv => h.window hv⟩

end Comparison
end STLC3
