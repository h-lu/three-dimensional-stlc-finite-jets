/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WallLinks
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


def view (D : β → Row) (g : Row → ℝ → ℝ) (z : β × ℝ) := g (D z.1) z.2

/-- Conditions needed only for the two short connections. -/
structure Corridor (V : Ultrafilter β) (D : β → Row) : Prop where
  region : Region V D
  arc : ∀ᶠ z in box V ℝ, (D z.1).A z.2 ∈ (D z.1).band z.2
  clear : ∀ᶠ z in box V ℝ, ∀ x ∈ (D z.1).band z.2, 0 ≤ (D z.1).margin z.2 x
  west : Stable V (view D Row.west)
  east : Stable V (view D Row.east)
  travel : Stable V (view D Row.L)
  positive : ∀ᶠ i in V, 0 < (D i).L 0
  narrow : Tendsto (fun i => (D i).width 0/(D i).L 0) (V : Filter β) (𝓝 0)

lemma Row.enclosed (R : Row) (ha : R.A t ∈ R.band t) :
    R.west t ≤ 0 ∧ 0 ≤ R.east t ∧ |R.west t| ≤ R.width t ∧ |R.east t| ≤ R.width t := by
  have h₁ := sub_nonpos.mpr ha.1
  have h₂ := sub_nonneg.mpr ha.2
  unfold Row.west Row.east Row.width
  rw [abs_of_nonpos h₁,abs_of_nonneg h₂]
  exact ⟨h₁,h₂,by linarith,by linarith⟩

lemma Region.rates (h : Region V D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in box V Pair,
      let R := D z.1
      |R.marginAt z.2-R.d z.2.1| ≤ C*|z.2.2| ∧
      |R.driveAt z.2-R.L z.2.1| ≤ C*|z.2.2| := by
  obtain ⟨C,hC,hc⟩ := (at_zero_time h).horizontal_variation h
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with z hz
  dsimp only
  rw [abs_sub_comm,abs_sub_comm (Row.driveAt _ _)]
  exact hz

lemma Region.speed_bound (h : Region V D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in box V Pair, |(D z.1).speed z.2| ≤ C :=
  pack_bounded (h.offset.value h h.clock)

end Comparison
end STLC3
