/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PositionTame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame
variable {l u h a b c w x y z t s k M L : ℝ} {f g : ℝ → ℝ}

open Position

lemma interior_descent (hx : x ∈ Icc l u) (hf : ∀ a ∈ Icc l u, AnalyticAt ℝ f a)
    (hl : h ≤ f l) (hu : h ≤ f u) (hh : f x < h) :
    ∃ y ∈ Ioo l u, f y < h ∧ Boundary f y ∧ deriv f y = 0 := by
  obtain ⟨y,hy,hd,hb⟩ := descend f hx
  have hle := hd.le (fun a ha =>
    (hf _ (uIcc_subset_Icc hx hy ha)).differentiableAt) right_mem_uIcc
  have ha := hle.trans_lt hh
  have hyl : l < y := hy.1.lt_of_ne (fun he => (not_lt.mpr hl) (he.symm ▸ ha))
  have hyu : y < u := hy.2.lt_of_ne (fun he => (not_lt.mpr hu) (he ▸ ha))
  have hB := (hb.resolve_left hyl.ne').resolve_left hyu.ne
  exact ⟨y,⟨hyl,hyu⟩,ha,hB,hB.zero (hf _ hy).deriv.continuousAt⟩

lemma interior_ascent (hx : x ∈ Icc l u) (hf : ∀ a ∈ Icc l u, AnalyticAt ℝ f a)
    (hl : f l ≤ h) (hu : f u ≤ h) (hh : h < f x) :
    ∃ y ∈ Ioo l u, h < f y ∧ Boundary f y ∧ deriv f y = 0 := by
  obtain ⟨y,hy,hh,hb,he⟩ := interior_descent (f := -f) hx
    (fun a ha => (hf a ha).fun_neg) (neg_le_neg hl) (neg_le_neg hu) (neg_lt_neg hh)
  simp only [Boundary,deriv.neg,neg_nonneg,neg_nonpos,neg_eq_zero] at hb he
  exact ⟨y,hy,neg_lt_neg_iff.mp hh,hb.symm,he⟩

lemma uniform_sign (hf : ∀ a ∈ Icc l u, ContinuousAt f a)
    (hn : ∀ a ∈ Icc l u, f a ≠ 0) :
    (∀ a ∈ Icc l u, 0 < f a) ∨ ∀ a ∈ Icc l u, f a < 0 := by
  by_cases h : ∀ a ∈ Icc l u, 0 < f a
  · exact .inl h
  push Not at h
  obtain ⟨x,hx,hx'⟩ := h
  right
  intro y hy
  by_contra! h
  have hs := uIcc_subset_Icc hx hy
  have hc : ContinuousOn f (uIcc x y) := fun _ ha => (hf _ (hs ha)).continuousWithinAt
  obtain ⟨z,hz,he⟩ := intermediate_value_uIcc hc (show (0:ℝ) ∈ uIcc (f x) (f y) from
    ⟨min_le_of_left_le hx',le_max_of_le_right h⟩)
  exact hn _ (hs hz) he

def quotient (f g : ℝ → ℝ) (w x : ℝ) := (g x+w)/f x

/-- The surcharge w is frozen. The selected horizontal position
comes from a finite list for this quotient, independent of the slope h. -/
structure Bracket (f g : ℝ → ℝ) (w h l u : ℝ) : Prop where
  first : ∀ a ∈ Icc l u, AnalyticAt ℝ f a
  second : ∀ a ∈ Icc l u, AnalyticAt ℝ g a
  nonzero : ∀ a ∈ Icc l u, f a ≠ 0
  left : h*f l - g l ≤ w
  right : h*f u - g u ≤ w
  witness : ∃ a ∈ Icc l u, w < h*f a - g a

theorem Bracket.critical (B : Bracket f g w h l u) :
    ∃ y ∈ Ioo l u, w < h*f y - g y ∧ Boundary (quotient f g w) y ∧
      deriv (quotient f g w) y = 0 := by
  have ha (a) (p : a ∈ Icc l u) : AnalyticAt ℝ (quotient f g w) a :=
    ((B.second a p).fun_add analyticAt_const).fun_div (B.first a p) (B.nonzero a p)
  obtain ⟨x,hx,hh⟩ := B.witness
  have hl := left_mem_Icc.mpr (hx.1.trans hx.2)
  have hu := right_mem_Icc.mpr (hx.1.trans hx.2)
  rcases uniform_sign (fun _ h => (B.first _ h).continuousAt) B.nonzero with hp|hn
  · obtain ⟨y,hy,he,hb,hd⟩ := interior_descent (h := h) hx ha
      ((le_div_iff₀ (hp _ hl)).mpr (by linarith [B.left]))
      ((le_div_iff₀ (hp _ hu)).mpr (by linarith [B.right]))
      ((div_lt_iff₀ (hp _ hx)).mpr (by linarith))
    have := (div_lt_iff₀ (hp _ (Ioo_subset_Icc_self hy))).mp he
    exact ⟨y,hy,by linarith,hb,hd⟩
  obtain ⟨y,hy,he,hb,hd⟩ := interior_ascent (h := h) hx ha
    ((div_le_iff_of_neg (hn _ hl)).mpr (by linarith [B.left]))
    ((div_le_iff_of_neg (hn _ hu)).mpr (by linarith [B.right]))
    ((lt_div_iff_of_neg (hn _ hx)).mpr (by linarith))
  have := (lt_div_iff_of_neg (hn _ (Ioo_subset_Icc_self hy))).mp he
  exact ⟨y,hy,by linarith,hb,hd⟩

end Comparison
end STLC3
