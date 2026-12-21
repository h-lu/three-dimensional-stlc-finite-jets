/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular Division
namespace Channel
variable {m : ℕ} {F : Frame} {X : System m} {i : Label m} (D : Channel F X i)
  {v : Input m} (hv : InCube v) {u : Input m} {t s r x z a b c e C L M : ℝ}
  {k n : ℕ} {p : Pair} {w : Space} {Q P : ℝ → State} {A B H T U Z : ℝ → ℝ}

variable {D hv} {δ : ℝ} {S : Space → ℝ}
open Position

open Tame.Preparation
namespace Short
variable {δ' γ : ℝ}

variable {P : Model D v} {U : Sample A H}


lemma position (P : Model D v) (U : Sample A H) :
    ∀ᶠ z in box tiny ℝ, (row P U z.1).A z.2 = A (dilate z) / width A z.1 ∧
      (row P U z.1).H z.2 = (1+z.2)*H (dilate z) := by
  filter_upwards [dilate_limit.eventually U.eq,tendsto_fst.eventually (U.eq.filter_mono tiny_le)]
    with z h₁ h₂
  change U.pos (dilate z) / width U.pos z.1 = _ ∧ (1+z.2)*U.level (dilate z) = _
  simp only [h₁.1,h₁.2,width,h₂.1,and_self]

lemma position_pack (P : Model D v) (U : Sample A H) (h : D.Contest v C A H) :
    Pack tiny (fun z : ℝ × ℝ => (row P U z.1).A z.2) := by
  obtain ⟨g,hg,_,he⟩ := (radius_stable h.known).factor
  have hh : Pack tiny (fun z : ℝ × ℝ => A z.1 / width A z.1) := by
    apply pack_scalar ℝ (a := fun t => A t / width A t) (C := 1)
    filter_upwards [tiny_pos] with t ht
    rw [abs_div,abs_of_pos (width_pos _ ht)]
    exact (div_le_one (width_pos _ ht)).mpr (width_abs _ ht)
  apply (hh.mul hg).congr
  filter_upwards [he,position P U] with z h₁ h₂
  simp only [Function.comp_apply,dilate_zero] at h₁
  rw [h₂.1,h₁]
  ring

lemma height_pack (P : Model D v) (U : Sample A H) (h : D.Contest v C A H) :
    Pack tiny (fun z : ℝ × ℝ => (row P U z.1).H z.2) := by
  have hh := (radius_stable h.finite.known).pack (C := C)
    (by simpa using h.bound.filter_mono tiny_le)
  apply (((pack_const tiny ℝ 1).add (pack_var tiny ℝ)).mul hh).congr
  exact (position P U).mono fun _ h => h.2.symm

lemma derivative (P : Model D v) (U : Sample A H) (h : D.Contest v C A H) :
    ∀ᶠ z in box tiny ℝ,
      deriv (row P U z.1).A z.2 = deriv A (dilate z) * z.1 / width A z.1 ∧
      deriv (row P U z.1).H z.2 = speed H (dilate z) := by
  filter_upwards [box_local (position P U),dilate_limit.eventually (regular.scalar h.known),
    dilate_limit.eventually h.finite.velocity,tendsto_fst.eventually tiny_pos] with z hz h₁ h₂ ht
  have hh : HasDerivAt (fun t => dilate (z.1,t)) z.1 z.2 := by
    simpa [dilate] using ((hasDerivAt_id' z.2).const_add (1:ℝ)).const_mul z.1
  constructor
  · have hd := (h₁.differentiableAt.hasDerivAt.comp z.2 hh).div_const (width A z.1)
    exact (hd.congr_of_eventuallyEq (hz.mono fun _ h => h.1)).deriv
  have hd := (h₂.comp z.2 hh).div_const z.1
  rw [mul_div_cancel_right₀ _ ht.ne'] at hd
  refine (hd.congr_of_eventuallyEq ?_).deriv
  filter_upwards [hz] with t ht'
  rw [ht'.2]
  dsimp [Function.comp_apply,Singular.height,dilate]
  field_simp

end Short
end Channel
end MonotoneChart
end STLC3
