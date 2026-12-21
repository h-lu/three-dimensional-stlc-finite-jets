/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CriticalMenu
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


structure Valid (V : Ultrafilter β) (D : β → Row) (d : β → ℝ) : Prop where
  region : Region V D
  positive : ∀ᶠ i in V, 0 < d i
  drives : ∀ᶠ z in box V ℝ, 0 ≤ (D z.1).L z.2
  margin : ∀ᶠ z in box V ℝ, d z.1 ≤ (D z.1).d z.2

lemma Slices.slide {D : β → Row} (h : Slices V D b) :
    ∀ᶠ s in 𝓝 (0:ℝ), Slices V (slid D s) b := by
  filter_upwards [translate_box h.regular,translate_box h.sectionAt] with s hr hs
  refine ⟨h.positive,hr.mono (fun _ h => ⟨h.clock,h.vertical⟩),?_⟩
  filter_upwards [hs] with z hz
  unfold slid
  refine ⟨?_,hz.interior,hz.limited,?_,?_,?_⟩
  · rw [Row.slide_d]; exact hz.positive
  · rw [Row.slide_d,Row.slide_margin]; exact hz.safe
  · rw [Row.slide_d,Row.slide_margin]; exact hz.west
  rw [Row.slide_d,Row.slide_margin]; exact hz.east

lemma Valid.intervals {D : β → Row} {d : β → ℝ} (h : Valid V D d) :
    ∃ b : ℝ, Slices V (fun i => (D i).component b) b ∧
      Valid V (fun i => (D i).component b) d := by
  have hh : ∀ᶠ z in box V ℝ, 0 < (D z.1).d z.2 := by
    filter_upwards [h.margin,tendsto_fst.eventually h.positive] with z hz hp
    exact hp.trans_le hz
  obtain ⟨b,hb⟩ := h.region.slices hh
  obtain ⟨⟨h₁,h₂,h₃,h₄,h₅⟩,hp,hd,hh⟩ := h
  exact ⟨b,hb,⟨h₁,h₂,h₃,h₄,h₅⟩,hp,hd,hh⟩

lemma Trial.driving {d : ℝ → ℝ} (h : Valid tiny (B.row W) d) :
    ∀ᶠ s in tiny, Driving tiny (slid (B.row W) s) ∧
      ∀ᶠ i in tiny, d i ≤ (B.row W i).d s := by
  filter_upwards [tiny_limit.eventually h.region.slide,tiny_limit.eventually (box_fixed h.drives),
    tiny_limit.eventually (box_fixed h.margin),stable_interval (B.drive_tame W),
    stable_interval (B.height_tame W)] with s hr hd he ht hh
  refine ⟨⟨hr,?_,?_,?_,?_⟩,he⟩
  · rw [slide_drive]
    exact ht
  · rw [slide_height]
    exact hh
  · filter_upwards [hd] with i hi
    simpa only [slid,Row.slide_L,add_zero] using! hi
  filter_upwards [he,h.positive] with i hi hp
  simpa only [slid,Row.slide_d,add_zero] using! hp.trans_le hi

end Comparison
end STLC3
