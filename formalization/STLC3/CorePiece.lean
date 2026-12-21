/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PilotBoost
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

variable {D : β → Row} {a f e : β × ℝ → ℝ} {p : β × ℝ → Pair}

variable {η δ τ C w : ℝ} {M : Pattern}

def Row.centreD (D : Row) := D.d 0

lemma local_interval {P : β × ℝ → Prop} (h : ∀ᶠ z in box V ℝ, P z) :
    ∃ w : ℝ, 0 < w ∧ ∀ᶠ i in V, ∀ s ∈ Icc 0 w, P (i,s) := by
  obtain ⟨u,hu,hh⟩ := box_bound h
  refine ⟨u/2,half_pos hu,?_⟩
  filter_upwards [hh] with i hi s hs
  exact hi s (by rw [Real.norm_of_nonneg hs.1]; exact hs.2.trans_lt (half_lt_self hu))

lemma Near.zone (h : Near V D a p) (hδ : 0 < δ) :
    ∀ᶠ z in box V ℝ, (a z,(p z).2) ∈ (D z.1).zone δ := by
  have h₂ : Tendsto (fun z => (p z).2 - (D z.1).A (a z)) (box V ℝ) (𝓝 0) :=
    (continuous_snd.tendsto _).comp h.close
  have hh : |(0:ℝ)| < δ := by simpa
  exact (h.small.abs.eventually_lt_const hh).and (h₂.abs.eventually_lt_const hh)

lemma Region.L_bound (h : Region V D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in V, |(D i).L 0| ≤ C := by
  obtain ⟨C,hC,hc⟩ := pack_bounded (graph_derivatives h).1
  exact ⟨C,hC,(box_zero V ℝ).eventually hc⟩

/-- A central piece with both endpoints still in the band. -/
def Core (V : Ultrafilter β) (D : β → Row) (M : Pattern) (d : β → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ η δ τ : ℝ, 0 < η → 0 < δ → 0 < τ →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in V, ∃ p q : Pair,
      (D i).inBand p ∧ (D i).inBand q ∧
        Step (D i) M ((D i).zone δ) η C τ (c*d i) p q

namespace Pilot
variable (P : Pilot V D a p f)
include P


lemma fee_bound (h : ∀ᶠ i in V, a (i,0) = 0) :
    ∀ᶠ i in V, (D i).centreD ≤ 2*(D i).fee := by
  filter_upwards [(box_zero V ℝ).eventually P.band,h] with i hi he
  rw [he] at hi
  exact hi.upper _ hi.inside

end Pilot
end Comparison
end STLC3
