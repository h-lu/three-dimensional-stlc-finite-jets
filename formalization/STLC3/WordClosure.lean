/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SystemClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Visit Tame.Preparation
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c : ℝ}
    {α : Type} {u : Ultrafilter α} {s : α → ℝ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] 
    {f : Family B D F i X univ K} {j k l : Fin n}

open Transport Scale

variable {κ : Type} {N : ℕ} {G : Portion κ N} {r : Fin n}
  {x y : Fin N} {D₀ : ℝ → ℝ}

namespace Drawn
variable (H : Drawn f G r)

variable {d : ℕ}
include H

lemma related [Finite κ] (ho : Function.Surjective G.l) :
    ∀ᶠ z in 𝓝 (0:State), ∀ b, AnalyticAt ℝ (G.Y b) (H.χ z) ∧
      ∃ j, Relates H.χ z (X.vertex j) (G.Y b) := by
  have ht := H.coordinates.toChart.continuousAt.tendsto
  rw [H.zero] at ht
  apply eventually_all.mpr
  intro b
  obtain ⟨x,rfl⟩ := ho b
  filter_upwards [ht.eventually (H.field (G.l x)).eventually_analyticAt,
    H.chart_near x] with z hz he
  exact ⟨hz,i (H.idx x),he⟩

lemma all_positions {P : State → Prop} (h : ∀ᶠ z in 𝓝 (0:State), P z) (x : Fin N) :
    ∀ᶠ s in tiny, ∀ v ∈ Icc (0:ℝ) 1, P ((f.segment (H.idx x)).q (s,v)) := by
  apply Eventually.filter_mono (tiny_le.trans nhdsWithin_le_nhds)
  apply Tame.tube (P := fun z => P ((f.segment (H.idx x)).q z)) isCompact_Icc
  intro v _
  have ht := (f.segment_state (H.idx x) v).continuousAt.tendsto
  rw [f.segment_zero] at ht
  exact ht.eventually h

theorem closure [Finite κ] (ho : Function.Surjective G.l) (hd : X.Cutoff d) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ s in tiny, ∀ x, (G.slot x).Closed G.Y G.d d L s := by
  obtain ⟨R,hR,hb⟩ := at_most (H.size G.E).2
  obtain ⟨L,hL,he⟩ := hd.uniform hR
  refine ⟨L,hL,eventually_all.mpr fun x => ?_⟩
  filter_upwards [hb,along_pos.mp (H.size G.E).1,H.all_positions (H.related ho) x,
    H.all_positions he x] with s hs hp hr hx v hv b
  have hu : |G.d G.E s| ≤ R := (abs_of_pos hp).le.trans hs
  obtain ⟨h₁,j₁,r₁⟩ := hr v hv G.E
  obtain ⟨h₂,j₂,r₂⟩ := hr v hv b
  have hg := hx v hv j₁ j₂ _ (G.d b s) hu ((G.L s) ∘ H.χ)
    (Transport.units (G.L s) (G.d G.E s) (G.Y G.E)) (Transport.units (G.L s) (G.d b s) (G.Y b))
    (units_analytic _ _ h₁) (units_analytic _ _ h₂)
    ((r₁.smul _).comp (units_relates ..)) ((r₂.smul _).comp (units_relates ..))
  change ∃ c : Fin (d+1) → ℝ, (∀ j, |c j| ≤ L) ∧
    ad _ _ _ (G.L s ((G.A x).q (s,v))) =
      ∑ j, c j • ad _ _ (j.val+2) (G.L s ((G.A x).q (s,v)))
  rw [H.state]
  exact hg

end Drawn
end Hierarchy.Family
end STLC3
