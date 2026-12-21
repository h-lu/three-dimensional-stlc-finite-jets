/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StationaryPiece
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

namespace Tight
variable (H : Tight V D b)
include H


lemma values : ∀ᶠ z in box V ℝ, ∀ x ∈ (D z.1).band z.2,
    let R := D z.1
    R.d 0 / 4 ≤ R.margin z.2 x ∧ R.margin z.2 x ≤ R.L 0 / 4 ∧
      R.L 0 / 4 ≤ R.drive z.2 x := by
  have hu := relative_bound (C := 1) H.peak_small (tendsto_fst.eventually H.passage.positive)
    (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [H.slices.peaks,H.slices.sectionAt,H.drive.margin,hu,
    H.passage.over_band H.passage.lower] with z hp hs hm hw hl x hx
  have hr := hl x hx
  simp only [Row.place,add_sub_cancel,Row.driveAt] at hr
  have hi : (D z.1).inBand (z.2,x) := hx
  refine ⟨le_trans ?_ (hs.safe x hx),le_trans (hp.upper x hx) ?_,(hr hi).1⟩
  · linarith only [hm.1]
  rw [one_mul,one_div,inv_mul_eq_div] at hw
  exact (le_abs_self _).trans hw.le

theorem hold (hn : ¬ Rapid V D) : Core V D plain (Row.centreD ∘ D) := by
  obtain ⟨C,hC,hc⟩ := H.passage.bounded
  obtain ⟨K,hK,hk⟩ := pack_bounded (pack_dot H.drive.region.height)
  obtain ⟨J,hJ,hj⟩ := pack_bounded (pack_dot H.drive.region.position)
  refine ⟨C,hC,?_⟩
  intro η δ τ hη hδ hτ
  let γ := min (η/2) (1/2/(J+K))
  have hγ : 0 < γ := lt_min (half_pos hη) (by positivity)
  have he : (J+K)*γ ≤ 1/2 := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  have h := not_rapid hn hγ (H.values.and (hk.and (hj.and (hc.and (H.passage.small_zone hδ)))))
  refine ⟨τ/8,by positivity,?_⟩
  filter_upwards [h,H.drive.positive] with i hi hp
  obtain ⟨t,⟨hv,hk,hj,hc,hz⟩,x,hx,hf⟩ := hi
  obtain ⟨hd,hl,ha⟩ := hv x hx
  obtain ⟨ha',hg,hf'⟩ := stationary_gain (a := (D i).a t ((D i).H t,x))
    (f := (D i).clockLine t x) (g := (D i).verticalLine t x)
    (u := deriv (D i).A t) (v := deriv (D i).H t)
    hη (min_le_left _ _) (add_pos hJ hK) he
    (hj.trans (le_add_of_nonneg_right hK.le)) (hk.trans (le_add_of_nonneg_left hJ.le))
    hp hd hl ha hf
  have hh : Holding (D i) η C (t,x) :=
    ⟨hp,⟨ha',(neg_le_abs _).trans (hc _ hx)⟩,hg,hf'⟩
  exact ⟨(t,x),(t,x),hx,hx,hh.step (hz x hx) hτ⟩

theorem stopped (hn : ¬ Rapid V D) : Window V D plain (Row.centreD ∘ D) :=
  (H.hold hn).connect H.passage (H.drive.positive.mono fun _ hp => hp.le)

end Tight
end Comparison
end STLC3
