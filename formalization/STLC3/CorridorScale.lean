/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NarrowCorridor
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


lemma stable_drive (h : Stable V (view D Row.L)) (hp : ∀ᶠ i in V, 0 < (D i).L 0) :
    ∀ᶠ z in box V ℝ,
      (D z.1).L 0 / 2 ≤ (D z.1).L z.2 ∧ (D z.1).L z.2 ≤ 2*(D z.1).L 0 := by
  filter_upwards [h.comparable,h.positive hp,tendsto_fst.eventually hp] with z hz ht hp
  rw [abs_of_pos ht,abs_of_pos (show 0 < view D Row.L (z.1,0) from hp)] at hz
  exact hz

namespace Corridor
variable (H : Corridor V D)
include H


lemma edge {g : Row → ℝ → ℝ} (hg : Stable V (view D g))
    (h : ∀ R : Row, ∀ t : ℝ, R.A t ∈ R.band t → |g R t| ≤ R.width t) :
    Tendsto (fun z => (|g (D z.1) z.2|+|deriv (g (D z.1)) z.2|)/(D z.1).L 0)
      (box V ℝ) (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := hg.estimate
  apply scaled_small (f := fun z : β × ℝ => |g (D z.1) z.2|+|deriv (g (D z.1)) z.2|)
    (a := fun z => (D z.1).L 0) (g := fun z => (D z.1).width 0) (C := C) (H.narrow.comp tendsto_fst)
  filter_upwards [hc,tendsto_fst.eventually ((box_zero V ℝ).eventually H.arc)] with z hz ha
  rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  exact hz.trans (mul_le_mul_of_nonneg_left ((h _ _ ha).trans (le_abs_self _)) hC.le)

lemma span :
    Tendsto (fun z => (D z.1).width z.2/(D z.1).L 0) (box V ℝ) (𝓝 0) := by
  have hw := H.edge H.west (fun R _ h => (R.enclosed h).2.2.1)
  have he := H.edge H.east (fun R _ h => (R.enclosed h).2.2.2)
  have h := hw.add he
  rw [zero_add] at h
  let g := fun z : β × ℝ => |(D z.1).west z.2|+|deriv (D z.1).west z.2|+
    (|(D z.1).east z.2|+|deriv (D z.1).east z.2|)
  apply scaled_small (C := 1) (g := g) (a := fun z => (D z.1).L 0)
  · simpa only [g,add_div] using h
  filter_upwards with z
  have he : (D z.1).width z.2 = (D z.1).east z.2 - (D z.1).west z.2 := by
    rw [Row.width,Row.east,Row.west]; ring
  rw [he,one_mul]
  apply (abs_sub _ _).trans
  apply le_trans _ (le_abs_self _)
  dsimp only [g]
  linarith only [abs_nonneg (deriv (D z.1).west z.2),abs_nonneg (deriv (D z.1).east z.2)]

lemma speed {g : Row → ℝ → ℝ} (hg : Stable V (view D g))
    (h : ∀ R : Row, ∀ t : ℝ, R.A t ∈ R.band t → |g R t| ≤ R.width t) :
    ∀ᶠ z in box V Pair, DifferentiableAt ℝ (g (D z.1)) z.2.1 ∧
      -((D z.1).L 0/4) < deriv (g (D z.1)) z.2.1 * (D z.1).speed z.2 := by
  obtain ⟨C,hC,hc⟩ := H.region.speed_bound
  have hh := relative_bound (C := C) (H.edge hg h) (tendsto_fst.eventually H.positive)
    (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [hc,(first_limit V).eventually hh,(first_limit V).eventually hg.bulk.analytic]
    with z hb hh ha
  refine ⟨ha.differentiableAt,?_⟩
  rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hh
  apply (abs_lt.mp ?_).1
  rw [abs_mul,mul_comm]
  apply (mul_le_mul hb (le_add_of_nonneg_left (abs_nonneg (g (D z.1) z.2.1)))
    (abs_nonneg _) hC.le).trans_lt
  rwa [one_div,inv_mul_eq_div] at hh

end Corridor
end Comparison
end STLC3
