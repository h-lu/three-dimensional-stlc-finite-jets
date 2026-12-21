/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Pivot
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Quadratic
open Module Sturm

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {l : Filter E} {A : E → V →L[ℝ] W} {Q : E → Form V}

def LinearFamily (A : E → V →L[ℝ] W) :=
  ∀ u : E → V, AnalyticAt ℝ u 0 → AnalyticAt ℝ (fun x => A x (u x)) 0

def BilinearFamily (Q : E → Form V) :=
  ∀ u v : E → V, AnalyticAt ℝ u 0 → AnalyticAt ℝ v 0 →
    AnalyticAt ℝ (fun x => Q x (u x) (v x)) 0

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma linear_zero (h : ∀ v : V, ∀ d : W →L[ℝ] ℝ, ∀ᶠ x in l, d (A x v) = 0) :
    ∀ᶠ x in l, ∀ v, A x v = 0 := by
  let B := finBasis ℝ V
  let C := finBasis ℝ W
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
    h (B i) (LinearMap.toContinuousLinearMap (C.coord j))))] with x hx
  have he : (A x).toLinearMap = 0 := by
    apply B.ext
    intro i
    apply C.ext_elem
    intro j
    rw [LinearMap.zero_apply,map_zero]
    exact hx i j
  exact fun v => DFunLike.congr_fun he v

lemma constraint_pivot (hl : Stable l) (ha : LinearFamily A) :
    (∀ᶠ x in l, ∀ v, A x v = 0) ∨
    ∃ (w : V) (d : W →L[ℝ] ℝ), ∀ᶠ x in l, d (A x w) ≠ 0 := by
  by_cases h : ∀ v : V, ∀ d : W →L[ℝ] ℝ, ∀ᶠ x in l, d (A x v) = 0
  · exact Or.inl (linear_zero h)
  push Not at h
  obtain ⟨w,d,hd⟩ := h
  refine Or.inr ⟨w,d,?_⟩
  exact (hl.decide_zero ((d.analyticAt _).comp (ha (fun _ => w) analyticAt_const))).resolve_left
    (fun he => hd (he.mono (fun _ h => not_not.mpr h)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma form_zero (h : ∀ w : V, ∀ᶠ x in l, Q x w w = 0) :
    ∀ᶠ x in l, ∀ v, Q x v v = 0 := by
  have hh (v w : V) : ∀ᶠ x in l, pair (Q x) v w = 0 := by
    filter_upwards [h v,h w,h (v+w)] with x hv hw he
    change Q x v w + Q x w v = 0
    simp only [map_add,add_apply] at he
    linarith
  let B := finBasis ℝ V
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
    hh (B i) (B j)))] with x hx
  let L := Q x + (Q x).flip
  have he : L.toLinearMap = 0 := by
    apply B.ext
    intro i
    have h₁ : (L (B i)).toLinearMap = 0 := B.ext (fun j => hx i j)
    exact ContinuousLinearMap.ext (fun v => DFunLike.congr_fun h₁ v)
  intro v
  have hz : Q x v v + Q x v v = 0 := DFunLike.congr_fun (DFunLike.congr_fun he v) v
  linarith

lemma form_pivot (hl : Stable l) (hq : BilinearFamily Q) :
    (∀ᶠ x in l, ∀ v, Q x v v = 0) ∨
    ∃ w, (∀ᶠ x in l, 0 < Q x w w) ∨ (∀ᶠ x in l, Q x w w < 0) := by
  by_cases h : ∀ w : V, ∀ᶠ x in l, Q x w w = 0
  · exact Or.inl (form_zero h)
  push Not at h
  obtain ⟨w,hw⟩ := h
  obtain ⟨b,hb⟩ := hl _ (hq (fun _ => w) (fun _ => w) analyticAt_const analyticAt_const)
  obtain ⟨x,hx,he⟩ := (hw.and_eventually hb).exists
  refine Or.inr ⟨w,?_⟩
  rcases lt_or_gt_of_ne hx with hn|hp
  · exact Or.inr (hb.mono (fun _ h => sign_eq_neg_one_iff.mp (h.trans (he.symm.trans (sign_neg hn)))))
  exact Or.inl (hb.mono (fun _ h => sign_eq_one_iff.mp (h.trans (he.symm.trans (sign_pos hp)))))

end Quadratic
end STLC3
