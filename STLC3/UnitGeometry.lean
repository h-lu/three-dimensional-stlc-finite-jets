/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaleForms
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

variable {L : Axis}


structure UnitPair (L : Axis) (V W : Field) : Prop where
  first : AnalyticAt ℝ V 0
  last : AnalyticAt ℝ W 0
  pos : ∀ᶠ q in 𝓝 0, L (V q) = 1
  neg : ∀ᶠ q in 𝓝 0, L (W q) = -1

lemma unit_pair (hi : X.speed L i ≠ 0) (hj : X.speed L j ≠ 0) :
    UnitPair L (eastField X L i) (westField X L j) := by
  have hv : AnalyticAt ℝ (X.vertex i) 0 := X.velocity_analytic _
  have hw : AnalyticAt ℝ (X.vertex j) 0 := X.velocity_analytic _
  refine ⟨unit_analytic hv hi,(unit_analytic hw hj).neg,unit_hit hv hi,?_⟩
  filter_upwards [unit_hit hw hj] with q h
  change L (-(unit L (X.vertex j) q)) = _
  rw [map_neg,h]

lemma tangent_deriv (ha : AnalyticAt ℝ V 0) (he : ∀ᶠ q in 𝓝 0, L (V q) = b) :
    ∀ᶠ q in 𝓝 0, ∀ p, L (fderiv ℝ V q p) = 0 := by
  filter_upwards [ha.eventually_analyticAt,he.eventually_nhds] with q hq hh p
  have hd : HasFDerivAt (L ∘ V) (0 : Axis) q :=
    (hasFDerivAt_const b q).congr_of_eventuallyEq hh
  exact DFunLike.congr_fun ((L.hasFDerivAt.comp q hq.differentiableAt.hasFDerivAt).unique hd) p

lemma UnitPair.bracket_zero (h : UnitPair L V W) :
    ∀ᶠ q in 𝓝 0, L (lie V W q) = 0 := by
  filter_upwards [tangent_deriv h.first h.pos,tangent_deriv h.last h.neg] with q hv hw
  rw [lie,map_sub,hv,hw,sub_zero]

lemma volume_plane (hv : T F a v = 1) (hw : T F a w = -1) (hu : T F a u = 0) :
    volume F v w u = area (Y F) F.Z (v+w) u := by
  rw [transverse,sub_eq_iff_eq_add] at hv hw hu
  simp only [volume,area,hv,hw,hu,map_add]
  ring

lemma UnitPair.det (h : UnitPair (T F a) V W) :
    ∀ᶠ q in 𝓝 0, determinant F V W q = area (Y F) F.Z ((V+W) q) (lie V W q) := by
  filter_upwards [h.pos,h.neg,h.bracket_zero] with q hv hw hu
  exact volume_plane hv hw hu

lemma minors_zero (hv : T F a (V q) = 1) (hw : T F a (W q) = -1) :
    minors F V W q = 0 ↔ (V+W) q = 0 := by
  constructor
  · intro hm
    have h₁ := sq_nonneg (area (X₀ F) (Y F) (V q) (W q))
    have h₂ := sq_nonneg (area (X₀ F) F.Z (V q) (W q))
    have h₃ := sq_nonneg (area (Y F) F.Z (V q) (W q))
    unfold minors at hm
    have hxy := eq_zero_of_pow_eq_zero (show area (X₀ F) (Y F) (V q) (W q)^2 = 0 by linarith)
    have hxz := eq_zero_of_pow_eq_zero (show area (X₀ F) F.Z (V q) (W q)^2 = 0 by linarith)
    have hyz := eq_zero_of_pow_eq_zero (show area (Y F) F.Z (V q) (W q)^2 = 0 by linarith)
    apply eq_zero (a := a)
    · rw [Pi.add_apply,map_add,hv,hw,add_neg_cancel]
    · rw [Pi.add_apply,map_add]
      rw [transverse,sub_eq_iff_eq_add] at hv hw
      rw [area,hv,hw] at hxy
      linarith only [hxy]
    rw [Pi.add_apply,map_add]
    rw [transverse,sub_eq_iff_eq_add] at hv hw
    rw [area,hv,hw] at hxz
    unfold area at hyz
    linarith only [hxz,congrArg (fun u => a*u) hyz]
  · intro h
    have he : W q = -V q := eq_neg_of_add_eq_zero_right h
    simp only [minors,area,he,map_neg]
    ring

def magnitude (F : Frame) (V : Field) (q : State) :=
  (Y F (V q))^2 + (F.Z (V q))^2

lemma magnitude_analytic (F : Frame) (hv : AnalyticAt ℝ V 0) :
    AnalyticAt ℝ (magnitude F V) 0 :=
  ((((Y F).analyticAt _).comp hv).fun_pow 2).fun_add (((F.Z.analyticAt _).comp hv).fun_pow 2)

lemma magnitude_zero (h : T F a (V q) = 0) :
    magnitude F V q = 0 ↔ V q = 0 := by
  constructor
  · unfold magnitude
    intro he
    exact eq_zero h (by nlinarith [sq_nonneg (F.Z (V q))]) (by nlinarith [sq_nonneg (Y F (V q))])
  intro he
  simp [magnitude,he]

lemma UnitPair.minor (h : UnitPair (T F a) V W) :
    ∀ᶠ q in 𝓝 0, minors F V W q = 0 ↔ magnitude F (V+W) q = 0 := by
  filter_upwards [h.pos,h.neg] with q hv hw
  exact (minors_zero hv hw).trans (magnitude_zero (a := a)
    (by rw [Pi.add_apply,map_add,hv,hw,add_neg_cancel])).symm


end Cut
end System
end STLC3
