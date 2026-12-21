/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RoomWindow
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

namespace Driving
variable (h : Driving V D)
include h


theorem comparable (hC : 0 < C) (hc : ∀ᶠ i in V, (D i).L 0 ≤ C*(D i).d 0) :
    Room V D false := by
  obtain ⟨K,hK,hk⟩ := h.region.rates
  obtain ⟨B,hB,hb⟩ := h.region.L_bound
  obtain ⟨δ,hδ,hd⟩ := box_bound hk
  let b := min (δ/2/B) (1/4/(K*C))
  have h₀ : 0 < b := lt_min (by positivity) (by positivity)
  have h₁ : b*B ≤ δ/2 := (le_div_iff₀ hB).mp (min_le_left _ _)
  have h₂ : b*(K*C) ≤ 1/4 := (le_div_iff₀ (mul_pos hK hC)).mp (min_le_right _ _)
  refine ⟨b,1/4,h₀,by norm_num,?_⟩
  have hs : Tendsto (@Prod.snd β ℝ) (box V ℝ) (𝓝 0) := tendsto_snd
  filter_upwards [tendsto_fst.eventually hb,tendsto_fst.eventually hc,tendsto_fst.eventually hd,
    tendsto_fst.eventually h.positive,h.margin,hs.abs.eventually_lt_const (by simpa using hδ)]
    with z hb hc hd hp hm ht x hx _
  have h₃ : |x| < δ :=
    ((hx.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) h₀.le)).trans h₁).trans_lt
      (half_lt_self hδ)
  have hl : |(D z.1).marginAt (z.2,x) - (D z.1).d z.2| ≤ K*|x| :=
    (hd (z.2,x) (by rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]; exact max_lt ht h₃)).1
  have hh := mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_left hc h₀.le)) hK.le
  linarith only [(abs_le.mp hl).1,hh,hm.1,mul_le_mul_of_nonneg_right h₂ hp.le]

lemma dominates (hn : ¬ Room V D false) (hC : 0 < C) :
    ∀ᶠ i in V, C*(D i).d 0 < (D i).L 0 := by
  have hh : ¬ ∀ᶠ i in V, (D i).L 0 ≤ C*(D i).d 0 := fun he => hn (h.comparable hC he)
  exact (Ultrafilter.eventually_not.mpr hh).mono fun _ hi => lt_of_not_ge hi

lemma advances (hn : ¬ Room V D false) :
    ∀ᶠ i in V, 0 < (D i).L 0 := by
  filter_upwards [h.dominates hn one_pos,h.positive] with i hi hp
  exact (mul_pos one_pos hp).trans hi

lemma ratio_small (hn : ¬ Room V D false) :
    Tendsto (fun i => (D i).d 0 / (D i).L 0) (V : Filter β) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.dominates hn (inv_pos.mpr hε),h.positive,h.advances hn] with i hi hp hl
  rw [Real.dist_eq,sub_zero,abs_of_pos (div_pos hp hl),div_lt_iff₀ hl]
  exact (inv_mul_lt_iff₀ hε).mp hi

end Driving
end Comparison
end STLC3
