/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.EastWall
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


lemma mirror_deriv {f : ℝ → ℝ} (h : HasDerivAt f x (-s)) :
    HasDerivAt (fun u => -f (-u)) x s := by
  have hh := (h.comp s (hasDerivAt_id' s).neg).neg
  simpa [Function.comp_def] using! hh

namespace Cruise
variable (h : Cruise R p ρ δ r₀) (A : Walls R δ k)
include h A


theorem west (hw : w ∈ Ioo 0 ρ) (hp : R.inBand (R.place p))
    (hx : p.2 < 0) (hs : -p.2 < k*w) :
    ∃ u ∈ Ioc 0 w, (r₀ (-u)).2 = 0 ∧ ∀ s ∈ Icc (-u) 0, 0 ≤ R.marginAt (r₀ s) := by
  have ht (s : ℝ) (hs : s ∈ Icc 0 w) : |-s| < ρ := by
    rw [abs_neg,abs_of_nonneg hs.1]
    exact hs.2.trans_lt hw.2
  let f := fun s => -(r₀ (-s)).2
  let g := fun s => -R.west (r₀ (-s)).1
  let df := fun s => -R.driveAt (r₀ (-s))
  let dg := fun s => deriv R.west (r₀ (-s)).1 * R.speed (r₀ (-s))
  have hf (s : ℝ) (hs : s ∈ Icc 0 w) : HasDerivAt f (df s) s :=
    mirror_deriv (h.shift (ht _ hs))
  have hg (s : ℝ) (hs : s ∈ Icc 0 w) : HasDerivAt g (dg s) s := by
    have hd : HasDerivAt R.west (deriv R.west (r₀ (-s)).1) (r₀ (-s)).1 :=
      (A.west _ (h.small _ (ht _ hs))).1.hasDerivAt
    exact mirror_deriv (hd.comp (-s) (h.time (ht _ hs)))
  have he (s : ℝ) (hs : s ∈ Icc 0 w) : 0 ≤ g s ∧ -k < dg s :=
    ⟨neg_nonneg.mpr (A.inner _ (h.small _ (ht _ hs))).1,(A.west _ (h.small _ (ht _ hs))).2⟩
  have hd (s : ℝ) (hs : s ∈ Icc 0 w) (hh : f s ∈ Icc 0 (g s)) :
      df s ≤ -k ∧ 0 ≤ R.marginAt (r₀ (-s)) := by
    have ha := h.small _ (ht _ hs)
    have hi := A.lower _ ha ((R.inBand_iff _).mpr
      ⟨neg_le_neg_iff.mp hh.2,(neg_nonneg.mp hh.1).trans (A.inner _ ha).2⟩)
    exact ⟨neg_le_neg hi.1,hi.2⟩
  obtain ⟨u,hu,h₀,hall⟩ := wall_hit hw.1
    (show 0 < f 0 by simpa [f,h.start]) (show f 0 ≤ g 0 by
      simp only [f,g,neg_zero,h.start]; exact neg_le_neg ((R.inBand_iff _).mp hp).1)
    (show f 0 < k*w by simpa [f,h.start]) hf hg he (fun s h h' => (hd s h h').1)
  refine ⟨u,hu,neg_eq_zero.mp h₀,?_⟩
  intro s hh
  have he : -s ∈ Icc 0 u := ⟨neg_nonneg.mpr hh.2,neg_le.mp hh.1⟩
  simpa using (hd _ ⟨he.1,he.2.trans hu.2⟩ (hall _ he)).2

end Cruise
end Comparison
end STLC3
