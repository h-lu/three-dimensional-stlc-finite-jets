/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WallHit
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

namespace Row
def west (R : Row) (t : ℝ) := R.lo t - R.A t
def east (R : Row) (t : ℝ) := R.hi t - R.A t
end Row

structure Walls (R : Row) (δ k : ℝ) : Prop where
  positive : 0 < k
  inner : ∀ p : Pair, ‖p‖ < δ → R.west p.1 ≤ 0 ∧ 0 ≤ R.east p.1
  west : ∀ p : Pair, ‖p‖ < δ → DifferentiableAt ℝ R.west p.1 ∧
    -k < deriv R.west p.1 * R.speed p
  east : ∀ p : Pair, ‖p‖ < δ → DifferentiableAt ℝ R.east p.1 ∧
    -k < deriv R.east p.1 * R.speed p
  lower : ∀ p : Pair, ‖p‖ < δ → R.inBand (R.place p) →
    k ≤ R.driveAt p ∧ 0 ≤ R.marginAt p

namespace Cruise
variable (h : Cruise R p ρ δ r₀) (A : Walls R δ k)
include h A


theorem east (hw : w ∈ Ioo 0 ρ) (hp : R.inBand (R.place p))
    (hx : 0 < p.2) (hs : p.2 < k*w) :
    ∃ u ∈ Ioc 0 w, (r₀ u).2 = 0 ∧ ∀ s ∈ Icc 0 u, 0 ≤ R.marginAt (r₀ s) := by
  have ht (s : ℝ) (hs : s ∈ Icc 0 w) : |s| < ρ := by
    rw [abs_of_nonneg hs.1]
    exact hs.2.trans_lt hw.2
  let f := fun s => (r₀ s).2
  let g := fun s => R.east (r₀ s).1
  let df := fun s => -R.driveAt (r₀ s)
  let dg := fun s => deriv R.east (r₀ s).1 * R.speed (r₀ s)
  have hf (s : ℝ) (hs : s ∈ Icc 0 w) : HasDerivAt f (df s) s := h.shift (ht _ hs)
  have hg (s : ℝ) (hs : s ∈ Icc 0 w) : HasDerivAt g (dg s) s :=
    by
      have hd : HasDerivAt R.east (deriv R.east (r₀ s).1) (r₀ s).1 :=
        (A.east _ (h.small s (ht _ hs))).1.hasDerivAt
      exact hd.comp s (h.time (ht _ hs))
  have he (s : ℝ) (hs : s ∈ Icc 0 w) : 0 ≤ g s ∧ -k < dg s :=
    ⟨(A.inner _ (h.small s (ht _ hs))).2,(A.east _ (h.small s (ht _ hs))).2⟩
  have hd (s : ℝ) (hs : s ∈ Icc 0 w) (hh : f s ∈ Icc 0 (g s)) :
      df s ≤ -k ∧ 0 ≤ R.marginAt (r₀ s) := by
    have ha := h.small s (ht _ hs)
    have hi := A.lower _ ha ((R.inBand_iff _).mpr ⟨(A.inner _ ha).1.trans hh.1,hh.2⟩)
    exact ⟨neg_le_neg hi.1,hi.2⟩
  obtain ⟨u,hu,h₀,hall⟩ := wall_hit hw.1
    (show 0 < f 0 by simpa [f,h.start]) (show f 0 ≤ g 0 by
      simp only [f,g,h.start]; exact ((R.inBand_iff _).mp hp).2)
    (show f 0 < k*w by simpa [f,h.start]) hf hg he (fun s h h' => (hd s h h').1)
  exact ⟨u,hu,h₀,fun s hh => (hd _ ⟨hh.1,hh.2.trans hu.2⟩ (hall _ hh)).2⟩

end Cruise
end Comparison
end STLC3
