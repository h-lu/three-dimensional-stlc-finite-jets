/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RowSlide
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


@[simp] lemma slide_drive (D : β → Row) (s : ℝ) :
    view (slid D s) Row.L = translated (view D Row.L) s := by
  ext z
  exact (D z.1).slide_L s z.2

@[simp] lemma slide_height (D : β → Row) (s : ℝ) :
    view (slid D s) Row.d = translated (view D Row.d) s := by
  ext z
  exact (D z.1).slide_d s z.2

lemma Corridor.slide (h : Corridor V D) (hw : Stable V (view D Row.width)) :
    ∀ᶠ s in 𝓝 (0:ℝ), Corridor V (slid D s) := by
  have hn := hw.small_ratio h.travel h.positive h.narrow
  filter_upwards [h.region.slide,h.west.translate,h.east.translate,h.travel.translate,
    box_fixed (h.travel.positive h.positive),hn,translate_box h.arc,translate_box h.clear]
    with s hr hw he ht hp hn ha hm
  refine ⟨hr,ha,?_,hw,he,?_,?_,?_⟩
  · filter_upwards [hm] with z hz x hx
    unfold slid
    rw [Row.slide_margin]
    exact hz _ hx
  · rwa [slide_drive]
  · filter_upwards [hp] with i hi
    simpa only [slid,Row.slide_L,add_zero] using! hi
  simp only [slid,Row.slide_L,add_zero]
  simpa only [Row.width,Row.slide,add_zero] using! hn

lemma Prepared.slide (h : Prepared V D) :
    ∀ᶠ s in 𝓝 (0:ℝ), Prepared V (slid D s) := by
  obtain ⟨γ,hγ,hg⟩ := h.rapid
  have hc := (Stable.constant V (fun i => (D i).fee) ℝ).small_ratio
    h.corridor.travel h.corridor.positive h.cost
  filter_upwards [h.corridor.slide h.size,h.size.translate,h.height.translate,
    box_fixed (h.height.positive h.positive),hc,translate_box h.band,translate_box h.eligible,
    translate_box hg] with s hs hw hd hp hc hb he hh
  refine ⟨hs,hw,?_,?_,h.fee,?_,?_,?_,γ,hγ,?_⟩
  · rwa [slide_height]
  · filter_upwards [hp] with i hi
    simpa only [slid,Row.slide_d,add_zero] using! hi
  · simpa only [slid,Row.slide_L,add_zero,view] using! hc
  · exact hb.mono fun _ hz => Row.slide_band _ hz
  · exact he.mono fun _ hz => Row.slide_eligible _ hz
  filter_upwards [hh] with z hz x hx
  unfold slid
  rw [Row.slide_margin]
  exact hz _ hx

end Comparison
end STLC3
