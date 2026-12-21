/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FreeCruise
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
    {p q y : Pair} {r₀ : ℝ → Pair}


namespace Cruise
variable (h : Cruise R p ρ δ r₀)
include h


lemma segment {l r : ℝ} (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hl : |l| < ρ) (hr : |r| < ρ) (hlr : l < r) (hτ : r-l ≤ τ)
    (hm : ∀ s ∈ Icc l r, 0 ≤ R.marginAt (r₀ s) ∧ m ≤ (r-l)*R.marginAt (r₀ s)) :
    Step R plain (R.zone δ) η C τ m (R.place (r₀ l)) (R.place (r₀ r)) := by
  let a := fun s => (r₀ (s+l)).1
  let X := fun s => (R.place (r₀ (s+l))).2
  let k := fun s => R.marginAt (r₀ (s+l))
  have hi (s : ℝ) (hs : s ∈ Icc 0 (r-l)) : s+l ∈ Icc l r :=
    ⟨le_add_of_nonneg_left hs.1,add_le_of_le_sub_right hs.2⟩
  have hs' (s : ℝ) (hs : s ∈ Icc 0 (r-l)) : |s+l| < ρ :=
    interval_abs hl hr (mem_uIcc_of_le (hi s hs).1 (hi s hs).2)
  refine Or.inr ⟨r-l,0,1,fun _ => 1,a,X,k,⟨sub_pos.mpr hlr,hτ⟩,⟨le_rfl,hC⟩,
    Or.inr rfl,plain_writes _,?_,?_,?_,?_,fun s hs => hm _ (hi s hs),?_⟩
  · simp [a,X,Row.place]
  · simp [a,X,Row.place]
  · exact fun s hs => R.place_zone (h.small _ (hs' s hs))
  · intro s hs
    have hv := (h.velocity _ (hs' s hs)).comp_add_const s l
    exact ((h.regular _ (hs' s hs)).comp (f := fun x => r₀ (x+l)) hv.continuousAt).continuousWithinAt
  intro s hs
  have hu := hs' s hs
  have ht : HasDerivAt a (R.speed (r₀ (s+l))) s := (h.time hu).comp_add_const s l
  refine ⟨ht.differentiableAt,?_,?_,?_⟩
  · rw [mul_one,zero_mul,add_zero]
    exact (h.horizontal hu).comp_add_const s l
  · rw [mul_one]
    exact (h.vertical hu).comp_add_const s l
  · rw [ht.deriv,mul_one]
    change |R.speed (r₀ (s+l))-R.speed (r₀ (s+l))| ≤ _
    rw [sub_self,abs_zero]
    exact mul_nonneg hη (hm _ (hi s hs)).1

end Cruise
end Comparison
end STLC3
