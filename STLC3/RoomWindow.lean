/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StraightTravel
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


lemma DriveBox.shrink (B : DriveBox R rev C b γ δ) (h : k ≤ δ) :
    DriveBox R rev C b γ k := by
  refine ⟨B.positive,B.base,B.gain,?_,?_,?_⟩
  · exact fun p hp => B.bound p (hp.trans_le h)
  · exact fun p hp => B.advancing p (hp.trans_le h)
  · exact fun p hp => B.margin p (hp.trans_le h)

theorem Room.window (hr : Room V D rev) (h : Driving V D) :
    Window V D plain (Row.centreD ∘ D) := by
  obtain ⟨C,b,γ,r,hC,hb,hγ,hr,hB⟩ := hr.boxes h
  refine ⟨1,one_pos,?_⟩
  intro η δ τ hη hδ hτ
  let a := min r (min δ τ)
  have ha : 0 < a := lt_min hr (lt_min hδ hτ)
  have hd : a ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have ht : a ≤ τ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ρ,hρ,hh⟩ := h.region.cruise ha
  let w := min (ρ/2) (min τ (min (1/2/C) (b/(2*C))))
  have hw₀ : 0 < w := lt_min (half_pos hρ) (lt_min hτ (lt_min (by positivity) (by positivity)))
  have hw : w ∈ Ioo 0 ρ := ⟨hw₀,(min_le_left _ _).trans_lt (half_lt_self hρ)⟩
  have hw₁ : w ≤ τ := (min_le_right _ _).trans (min_le_left _ _)
  have hw₂ : w ≤ min (1/2/C) (b/(2*C)) := (min_le_right _ _).trans (min_le_right _ _)
  have h₁ := (le_div_iff₀' hC).mp (hw₂.trans (min_le_left _ _))
  have h₂ := (le_div_iff₀' (show 0 < 2*C by positivity)).mp (hw₂.trans (min_le_right _ _))
  refine ⟨w*γ,mul_pos hw₀ hγ,?_⟩
  filter_upwards [hB,hh] with i hBi hi
  obtain ⟨r₀,h₀⟩ := hi 0 (by simpa)
  have hx := hBi.shrink (show a ≤ r from min_le_left _ _)
  have he : Travel (D i) plain ((D i).zone a) η 1 τ (w*γ*(D i).d 0) := by
    cases rev
    · exact hx.left h₀ hw h₁ h₂ hη.le hw₁ ht
    exact hx.right h₀ hw h₁ h₂ hη.le hw₁ ht
  exact he.weaken ((D i).zone_mono hd) le_rfl
    (by rw [mul_assoc]; exact mul_nonneg hw₀.le hBi.gain) le_rfl le_rfl

end Comparison
end STLC3
