/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ReferenceDrive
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


structure DriveBox (R : Row) (rev : Bool) (C b γ δ : ℝ) : Prop where
  positive : 0 < C
  base : 0 ≤ R.L 0
  gain : 0 ≤ γ*R.d 0
  bound : ∀ p : Pair, ‖p‖ < δ → |R.driveAt p| ≤ C*(R.L 0 + |p.2|)
  advancing : ∀ p : Pair, ‖p‖ < δ → |p.2| ≤ b*R.L 0 → 0 ≤ R.driveAt p
  margin : ∀ p : Pair, ‖p‖ < δ → |p.2| ≤ b*R.L 0 → side rev p.2 →
    γ*R.d 0 ≤ R.marginAt p

theorem Room.boxes (hr : Room V D rev) (h : Driving V D) :
    ∃ C b γ δ : ℝ, 0 < C ∧ 0 < b ∧ 0 < γ ∧ 0 < δ ∧ ∀ᶠ i in V,
      DriveBox (D i) rev C b γ δ := by
  obtain ⟨a,γ,ha,hγ,hm⟩ := hr
  obtain ⟨L,hL,hl⟩ := h.region.rates
  obtain ⟨δ,hδ,hb⟩ := box_bound (hl.and ((first_limit V).eventually (h.drive.and hm)))
  let b := min a (1/2/L)
  have hb₀ : 0 < b := lt_min ha (by positivity)
  refine ⟨2+L,b,γ,δ,by positivity,hb₀,hγ,hδ,?_⟩
  filter_upwards [hb,h.nonnegative,h.positive] with i hi h₀ hp
  let R := D i
  change 0 ≤ R.L 0 at h₀
  have hh (p : Pair) (hs : ‖p‖ < δ) :
      |R.driveAt p - R.L p.1| ≤ L*|p.2| ∧
      R.L 0/2 ≤ R.L p.1 ∧ R.L p.1 ≤ 2*R.L 0 := ⟨(hi p hs).1.2,(hi p hs).2.1⟩
  refine ⟨by positivity,h₀,(mul_pos hγ hp).le,?_,?_,?_⟩
  · intro p hs
    obtain ⟨he,h₁,h₂⟩ := hh p hs
    change |R.driveAt p| ≤ (2+L)*(R.L 0 + |p.2|)
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,(abs_le.mp he).1,(abs_le.mp he).2,h₀,
      mul_nonneg hL.le h₀,abs_nonneg p.2]
  · intro p hs hv
    obtain ⟨he,h₁,_⟩ := hh p hs
    have h' : L*|p.2| ≤ 1/2*R.L 0 := by
      apply (mul_le_mul_of_nonneg_left hv hL.le).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((le_div_iff₀' hL).mp (min_le_right _ _)) h₀
    change 0 ≤ R.driveAt p
    linarith only [(abs_le.mp he).1,h',h₁]
  · intro p hs hv ht
    exact (hi p hs).2.2 _ (hv.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h₀)) ht

end Comparison
end STLC3
