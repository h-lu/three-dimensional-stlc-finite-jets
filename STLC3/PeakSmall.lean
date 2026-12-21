/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowPeak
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


namespace Corridor
variable (H : Corridor V D)
include H


theorem over_band {P : β × Pair → Prop} (hp : ∀ᶠ z in box V Pair, P z) :
    ∀ᶠ z in box V ℝ, ∀ x ∈ (D z.1).band z.2, P (z.1,z.2,x-(D z.1).A z.2) := by
  obtain ⟨r,hr,hh⟩ := box_bound hp
  have hs : Tendsto (@Prod.snd β ℝ) (box V ℝ) (𝓝 0) := tendsto_snd
  filter_upwards [H.arc,H.width_small.eventually_lt_const hr,tendsto_fst.eventually hh,
    hs.abs.eventually_lt_const (by simpa using hr)] with z ha hw hh ht x hx
  apply hh
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff]
  have he : |x-(D z.1).A z.2| ≤ (D z.1).width z.2 := by
    rw [abs_le,Row.width]
    constructor <;> linarith only [hx.1,hx.2,ha.1,ha.2]
  exact ⟨ht,he.trans_lt hw⟩

lemma peak_change (hp : ∀ᶠ z in box V ℝ, Peak (D z.1) z.2) :
    Tendsto (fun z => ((D z.1).peak z.2 - (D z.1).d z.2)/(D z.1).L 0) (box V ℝ) (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := H.region.rates
  apply scaled_small (C := C) (g := view D Row.width) (a := fun z => (D z.1).L 0) H.span
  filter_upwards [H.over_band hc,hp,H.arc] with z hz hp ha
  obtain ⟨x,hx,he⟩ := hp.attains
  have hh : |(D z.1).margin z.2 x - (D z.1).d z.2| ≤ C*|x-(D z.1).A z.2| := by
    simpa only [Row.marginAt,Row.place,add_sub_cancel] using (hz x hx).1
  rw [he] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (le_abs_self _)) hC.le)
  rw [abs_le,view,Row.width]
  constructor <;> linarith only [hx.1,hx.2,ha.1,ha.2]

end Corridor

structure Tight (V : Ultrafilter β) (D : β → Row) (b : ℝ) : Prop
    extends Channel V D b where
  left : ¬ Room V D false
  right : ¬ Room V D true

namespace Tight
variable (H : Tight V D b)
include H

lemma passage : Corridor V D := H.corridor H.left H.right

lemma peak_small :
    Tendsto (fun z => (D z.1).peak z.2/(D z.1).L 0) (box V ℝ) (𝓝 0) := by
  have hd : Tendsto (fun z => (D z.1).d z.2/(D z.1).L 0) (box V ℝ) (𝓝 0) := by
    exact scaled_small (f := view D Row.d) (a := fun z => (D z.1).L 0)
      (g := fun z => (D z.1).d 0) (C := 2)
      ((H.drive.ratio_small H.left).comp tendsto_fst)
      (H.drive.height.comparable.mono fun _ hz => hz.2)
  have hh := (H.passage.peak_change H.slices.peaks).add hd
  rw [zero_add] at hh
  exact hh.congr' (Eventually.of_forall fun _ => by rw [← add_div,sub_add_cancel])

end Tight
end Comparison
end STLC3
