/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StraightCruise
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


lemma left (B : DriveBox R false C b γ δ) (h : Cruise R 0 ρ δ r₀)
    (hw : w ∈ Ioo 0 ρ) (h₁ : C*w ≤ 1/2) (h₂ : 2*C*w ≤ b)
    (hη : 0 ≤ η) (hτ : w ≤ τ) (hd : δ ≤ τ) :
    Travel R plain (R.zone δ) η 1 τ (w*γ*R.d 0) := by
  have hw' : |w| < ρ := by rw [abs_of_pos hw.1]; exact hw.2
  have h₀ : |(0:ℝ)| < ρ := by simpa using hw.1.trans hw.2
  have hm (s : ℝ) (hs : s ∈ Icc 0 w) : 0 ≤ R.marginAt (r₀ s) ∧
      w*γ*R.d 0 ≤ (w-0)*R.marginAt (r₀ s) := by
    have ht : |s| ≤ w := by rw [abs_of_nonneg hs.1]; exact hs.2
    have he := B.margin _ (h.small _ (ht.trans_lt hw.2))
      (B.stays h hw h₁ h₂ ht) (B.forward h hw h₁ h₂ hs)
    rw [sub_zero,mul_assoc]
    exact ⟨B.gain.trans he,mul_le_mul_of_nonneg_left he hw.1.le⟩
  have he := h.segment hη zero_le_one h₀ hw' hw.1 (by simpa) hm
  rw [h.start,show R.place 0 = R.onArc 0 from R.place_zero 0] at he
  refine ⟨0,(r₀ w).1,R.onArc 0,R.place (r₀ w),Or.inl ⟨rfl,he.ends.1,rfl⟩,he,?_⟩
  have hs := h.small _ hw'
  rw [Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hs
  have hx := B.forward h hw h₁ h₂ (right_mem_Icc.mpr hw.1.le)
  have hh := horizontal_step (τ := τ) R η le_rfl hs.1 hs.2
    (show |(0:ℝ)| < δ by simpa using (abs_nonneg _).trans_lt hs.2) hx
    (by rw [zero_sub,← abs_of_nonpos hx]; exact hs.2.le.trans hd)
  rwa [R.place_zero,Prod.mk.eta] at hh

lemma right (B : DriveBox R true C b γ δ) (h : Cruise R 0 ρ δ r₀)
    (hw : w ∈ Ioo 0 ρ) (h₁ : C*w ≤ 1/2) (h₂ : 2*C*w ≤ b)
    (hη : 0 ≤ η) (hτ : w ≤ τ) (hd : δ ≤ τ) :
    Travel R plain (R.zone δ) η 1 τ (w*γ*R.d 0) := by
  have hw' : |-w| < ρ := by rw [abs_neg,abs_of_pos hw.1]; exact hw.2
  have h₀ : |(0:ℝ)| < ρ := by simpa using hw.1.trans hw.2
  have hm (s : ℝ) (hs : s ∈ Icc (-w) 0) : 0 ≤ R.marginAt (r₀ s) ∧
      w*γ*R.d 0 ≤ (0- -w)*R.marginAt (r₀ s) := by
    have ht : |s| ≤ w := abs_le.mpr ⟨hs.1,hs.2.trans hw.1.le⟩
    have he := B.margin _ (h.small _ (ht.trans_lt hw.2))
      (B.stays h hw h₁ h₂ ht) (B.backward h hw h₁ h₂ hs)
    rw [zero_sub,neg_neg,mul_assoc]
    exact ⟨B.gain.trans he,mul_le_mul_of_nonneg_left he hw.1.le⟩
  have he := h.segment hη zero_le_one hw' h₀ (neg_neg_of_pos hw.1) (by simpa) hm
  rw [h.start,show R.place 0 = R.onArc 0 from R.place_zero 0] at he
  refine ⟨(r₀ (-w)).1,0,R.place (r₀ (-w)),R.onArc 0,?_,he,Or.inl ⟨rfl,he.ends.2,rfl⟩⟩
  have hs := h.small _ hw'
  rw [Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hs
  have hx := B.backward h hw h₁ h₂ (left_mem_Icc.mpr (neg_nonpos.mpr hw.1.le))
  have hh := horizontal_step (τ := τ) R η le_rfl hs.1
    (show |(0:ℝ)| < δ by simpa using (abs_nonneg _).trans_lt hs.2) hs.2 hx
    (by rw [sub_zero,← abs_of_nonneg hx]; exact hs.2.le.trans hd)
  rwa [R.place_zero,Prod.mk.eta] at hh

end DriveBox
end Comparison
end STLC3
