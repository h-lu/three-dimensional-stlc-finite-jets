/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation SecondOrder Sheet

namespace Slot
variable {B : Slot} {u t : ℝ → ℝ} {W : Field} {s v : ℝ} {k : ℕ}

variable {κ : Type} {n : ℕ} {Y : κ → Field} {d : κ → ℝ → ℝ}
    {z : Domain} {a b f : Domain → ℝ}

open OnStrip

variable {l r x y : ℝ → ℝ} {M H J K T : Value tiny}

namespace Range
variable (p : Range l r)
include p

lemma difference (ht : 0 < along tiny B.span) (hf : Smooth f)
    (hd : ∀ u, Between l r u → observe u (B.slope f) ≲ₐ M)
    (hx : Between l r x) (hy : Between l r y) :
    observe y f - observe x f ≲ₐ B.elapsed l r * M := by
  have step (x y : ℝ → ℝ) (hx : Between l r x) (hy : Between l r y)
      (hxy : along tiny x ≤ along tiny y) :
      observe y f - observe x f ≲ₐ B.elapsed l r * M := by
    obtain ⟨u,hu,he⟩ := (p.sub hx hy hxy).mean ht hf
    rw [he]
    exact (p.term ht hx hy hxy).mul (hd u (subset hx hy hu))
  rcases le_total (along tiny x) (along tiny y) with h|h
  · exact step x y hx hy h
  rw [← neg_sub,Dominated.neg_left]
  exact step y x hy hx h

/-- Absorb the term at the maximum, using only short elapsed time. -/
lemma propagate (ht : 0 < along tiny B.span) (hs : along tiny B.span ≪ₐ 1)
    (hf : Smooth f) (hm : 0 ≤ M)
    (hd : ∀ u, Between l r u → observe u (B.slope f) ≲ₐ M + |observe u f|)
    (hx : Between l r x) (hy : Between l r y) :
    observe y f - observe x f ≲ₐ B.elapsed l r * (M + |observe x f|) := by
  obtain ⟨v,hv,he⟩ := p.peak hf
  have h₁ := Scale.first hm (abs_nonneg (observe x f))
  have h₂ := Dominated.abs_left.mp (Scale.last hm (abs_nonneg (observe x f)))
  have hh : ∀ u, Between l r u → observe u (B.slope f) ≲ₐ M + |observe v f| :=
    fun u hu => (hd u hu).trans (below (add_nonneg hm (abs_nonneg _))
      (add_le_add_right (he u hu) _))
  have hj := p.difference ht hf hh hx hv
  rw [mul_add] at hj
  have ht' := p.short ht hs
  have h₃ : observe v f ≲ₐ M + |observe x f| := by
    have hp := add_nonneg hm (abs_nonneg (observe x f))
    have hq := mul_nonneg (p.positive ht) (abs_nonneg (observe v f))
    have h₄ := h₁.trans (Scale.first hp hq)
    have h₅ := (hj.take ((ht'.weak.bounded _).trans h₄) (Scale.last hp hq)).add
      (h₂.trans (Scale.first hp hq))
    rw [sub_add_cancel] at h₅
    exact h₅.absorb (Faint.abs_right.mp (ht'.bounded _))
  exact p.difference ht hf (fun u hu =>
    (hh u hu).take h₁ (Dominated.abs_left.mpr h₃)) hx hy

lemma stable (ht : 0 < along tiny B.span) (hs : along tiny B.span ≪ₐ 1)
    (hf : Smooth f) (hd : ∀ u, Between l r u → observe u (B.slope f) ≲ₐ observe u f)
    (hx : Between l r x) (hy : Between l r y) :
    observe y f - observe x f ≪ₐ observe x f := by
  have hh := p.propagate ht hs hf (M := 0) le_rfl
    (fun u hu => by rw [zero_add,Dominated.abs_right]; exact hd u hu) hx hy
  rw [zero_add] at hh
  exact hh.faint (Faint.abs_right.mp ((p.short ht hs).bounded _))

end Range
end Slot
end Transport
end STLC3
