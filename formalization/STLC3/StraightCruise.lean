/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DriveBox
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

namespace DriveBox
variable (B : DriveBox R rev C b γ δ) (h : Cruise R 0 ρ δ r₀)
    (hw : w ∈ Ioo 0 ρ) (h₁ : C*w ≤ 1/2) (h₂ : 2*C*w ≤ b)
include B h hw h₁ h₂

lemma stays (ht : |t| ≤ w) : |(r₀ t).2| ≤ b*R.L 0 := by
  have hC := B.positive
  refine le_trans (growth_nonneg (f := fun t => (r₀ t).2) (g := fun t => -R.driveAt (r₀ t))
    hC B.base ((mul_le_mul_of_nonneg_left ht hC.le).trans h₁) (by simp [h.start]) ?_) ?_
  swap
  · exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left ht (by positivity)).trans h₂) B.base
  intro s hs
  have hl := (hs.trans ht).trans_lt hw.2
  exact ⟨h.shift hl,by rw [abs_neg]; exact B.bound _ (h.small _ hl)⟩

lemma monotone : AntitoneOn (fun t => (r₀ t).2) (Icc (-w) w) := by
  have he (s : ℝ) (hs : s ∈ Icc (-w) w) := h.shift ((abs_le.mpr hs).trans_lt hw.2)
  apply antitoneOn_of_deriv_nonpos (convex_Icc (-w) w)
    (fun _ hs => (he _ hs).continuousAt.continuousWithinAt)
    (fun _ hs => (he _ (interior_subset hs)).differentiableAt.differentiableWithinAt)
  intro s hs
  have hl := interior_subset hs
  have ht := abs_le.mpr hl
  rw [(he s hl).deriv]
  exact neg_nonpos.mpr (B.advancing _ (h.small _ (ht.trans_lt hw.2)) (B.stays h hw h₁ h₂ ht))

lemma forward (hs : s ∈ Icc 0 w) : (r₀ s).2 ≤ 0 := by
  have h₀ : 0 ∈ Icc (-w) w := abs_le.mp (by simpa using hw.1.le)
  have hi := B.monotone h hw h₁ h₂ h₀ ⟨h₀.1.trans hs.1,hs.2⟩ hs.1
  simpa only [h.start,Prod.snd_zero] using hi

lemma backward (hs : s ∈ Icc (-w) 0) : 0 ≤ (r₀ s).2 := by
  have h₀ : 0 ∈ Icc (-w) w := abs_le.mp (by simpa using hw.1.le)
  have hi := B.monotone h hw h₁ h₂ ⟨hs.1,hs.2.trans h₀.2⟩ h₀ hs.2
  simpa only [h.start,Prod.snd_zero] using hi

end DriveBox
end Comparison
end STLC3
