/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FrozenVelocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α : Type} {u : Ultrafilter α}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m : ℕ} {X : System m} {v : Input m} {φ : α × E → State}
    {U : α × E → E} {d : α → ℝ} {D : ℝ}

/-- A fixed control in spatial coordinates depending on an external
parameter. The factor d rescales physical time, and stays frozen. -/
structure Rescaled (u : Ultrafilter α) (X : System m) (v : Input m) (φ : α × E → State)
    (d : α → ℝ) (U : α × E → E) : Prop where
  pack : Pack u U
  center : Tendsto φ (box u E) (𝓝 0)
  scale : ∃ D, Tendsto d (u : Filter α) (𝓝 D)
  field : ∀ᶠ z in box u E, Relates (fun x => φ (z.1,x)) z.2
    (fun x => U (z.1,x)) (d z.1 • X.velocity v)

lemma Rescaled.flow (h : Rescaled u X v φ d U) (hv : InCube v) :
    ∃ r : α × ℝ × E → E, Shift u r ∧ ∀ᶠ z in box u (ℝ × E),
      φ (z.1,r z) = X.evolve hv (d z.1*z.2.1) (φ (z.1,z.2.2)) := by
  obtain ⟨r,hr,hl,hi,he⟩ := pack_flow h.pack
  obtain ⟨D,hD⟩ := h.scale
  have ht := box_lift hl
  let y := fun z => φ (z.1,r z)
  have hd : ∀ᶠ z in box u (ℝ × E), HasDerivAt (fun t => y (z.1,t,z.2.2))
      (d z.1 • X.velocity v (y z)) z.2.1 := by
    filter_upwards [he,ht.eventually h.field] with z ha hb
    have hc := hb.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt
      (f := fun t => r (z.1,t,z.2.2)) z.2.1 ha
    rw [hb.atPoint] at hc
    exact hc
  have h₀ := box_lift (pack_input (pack_snd u ℝ E) (Eventually.of_forall fun _ => rfl))
  refine ⟨r,⟨hr,hi⟩,?_⟩
  filter_upwards [frozen_flow hv (h.center.comp ht) hD hd,h₀.eventually hi] with z hh hz
  simp only [Function.comp_apply,hz] at hh
  exact hh

end Tame.Preparation
end STLC3
