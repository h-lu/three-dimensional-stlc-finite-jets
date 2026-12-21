/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StableFibre
public import STLC3.TinyInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α ι : Type} {u : Ultrafilter α}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : α × ℝ → E} {H : α → ℝ × ℝ → ℝ} {B : E × ℝ → ℝ}
    {G : ι → (E × ℝ) × ℝ → ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma cell_zero (p : α × ℝ → E) (H : Grid α → ℝ) (B : E × ℝ → ℝ) (i : Grid α) :
    cell p H B (i,0) = ((param p i,centre i),H i) := by
  simp [cell,position,gap]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma cell_stable {g : (E × ℝ) × ℝ → ℝ}
    (h : Rectangle (tower (Centres u) tiny) (param p) centre
      (observe H) (fun x => step x.1) B g) :
    ∀ᶠ i in Centres u, Stable tiny (fibre (g ∘ cell p (observe H) B) i) := by
  apply Stable.unzoom step_pos
  apply Relative.congr (cell_change h) _ EventuallyEq.rfl
  exact Eventually.of_forall fun _ => by simp [zoom,cell_zero]

theorem strong_box [Fintype ι] (u : Ultrafilter α) (hp : ∀ i, Func (fun r => p (i,r)))
    (hH : ∀ i, Func (H i)) (hg : ∀ j, Func (G j)) :
    ∃ B, HeightBox u p H G B ∧ ∀ᶠ i in Centres u, ∀ j, Stable tiny
      (fibre (G j ∘ cell p (observe H) B) i) := by
  obtain ⟨B,hB,h₀,hG⟩ := (free u tiny p).rectangle (observe H) hg
  exact ⟨B,⟨hB,h₀,position_common u tiny p hB,fun j => cell_common (hG j),
    stable_gap u hp hH hB⟩,eventually_all.mpr fun j => cell_stable (hG j)⟩

end Tame.Preparation
end STLC3
