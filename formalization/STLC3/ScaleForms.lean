/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AnalyticFloor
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


lemma Preserves.congr {G J : State → ℝ} (hp : Preserves F a G)
    (he : ∀ᶠ q in 𝓝 0, G q = 0 ↔ J q = 0) : Preserves F a J := by
  intro hh
  have ht := (point_analytic F a).continuousAt.tendsto
  rw [point_zero] at ht
  have h := hp ((hh.and (ht.eventually he)).mono fun _ hx => hx.2.mpr hx.1)
  exact (h.and he).mono fun _ hx => hx.2.mp hx.1

lemma field_smul (b : State → ℝ) (V : Field) (q : State) :
    (b • V) q = b q • V q := rfl

lemma det_scale (F : Frame) {b c : State → ℝ} (hb : DifferentiableAt ℝ b q)
    (hc : DifferentiableAt ℝ c q) (hv : DifferentiableAt ℝ V q)
    (hw : DifferentiableAt ℝ W q) :
    determinant F (b • V) (c • W) q = (b q*c q)^2 * determinant F V W q := by
  have h : lie (b • V) (c • W) q =
      (b q*c q) • lie V W q + fderiv ℝ c q (b q • V q) • W q -
        fderiv ℝ b q (c q • W q) • V q := by
    rw [lie,lie,fderiv_smul hc hw,fderiv_smul hb hv]
    simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,map_smul,field_smul]
    module
  rw [determinant,h,determinant]
  simp only [volume,area,map_add,map_sub,map_smul,field_smul,smul_eq_mul]
  ring

lemma area_scale (L N : Axis) (b c : ℝ) (p q : State) :
    area L N (b • p) (c • q) = b*c*area L N p q := by
  simp only [area,map_smul,smul_eq_mul]
  ring

lemma minors_scale (F : Frame) (b c : State → ℝ) (V W : Field) (q : State) :
    minors F (b • V) (c • W) q = (b q*c q)^2 * minors F V W q := by
  simp only [minors,field_smul,area_scale]
  ring

lemma rescale_forms {b c : State → ℝ} (hb : AnalyticAt ℝ b 0)
    (hc : AnalyticAt ℝ c 0) (hv : AnalyticAt ℝ V 0) (hw : AnalyticAt ℝ W 0)
    (h₁ : b 0 ≠ 0) (h₂ : c 0 ≠ 0) (F : Frame) :
    ∀ᶠ q in 𝓝 0,
      (determinant F V W q = 0 ↔ determinant F (b • V) (c • W) q = 0) ∧
      (minors F V W q = 0 ↔ minors F (b • V) (c • W) q = 0) := by
  filter_upwards [hb.continuousAt.eventually_ne h₁,hc.continuousAt.eventually_ne h₂,
    hb.eventually_analyticAt,hc.eventually_analyticAt,hv.eventually_analyticAt,
    hw.eventually_analyticAt] with q he₁ he₂ h₃ h₄ h₅ h₆
  have h := pow_ne_zero 2 (mul_ne_zero he₁ he₂)
  rw [det_scale F h₃.differentiableAt h₄.differentiableAt h₅.differentiableAt h₆.differentiableAt,
    minors_scale]
  simp only [mul_eq_zero,h,false_or,and_self]

lemma unit_forms (hi : X.speed L i ≠ 0) (hj : X.speed L j ≠ 0) (F : Frame) :
    ∀ᶠ q in 𝓝 0,
      (determinant F (X.vertex i) (X.vertex j) q = 0 ↔
        determinant F (eastField X L i) (westField X L j) q = 0) ∧
      (minors F (X.vertex i) (X.vertex j) q = 0 ↔
        minors F (eastField X L i) (westField X L j) q = 0) := by
  have hv : AnalyticAt ℝ (X.vertex i) 0 := X.velocity_analytic _
  have hw : AnalyticAt ℝ (X.vertex j) 0 := X.velocity_analytic _
  have hb := ((L.analyticAt _).comp hv).inv hi
  have hc := ((L.analyticAt _).comp hw).inv hj
  have he : westField X L j = (fun q => -(L (X.vertex j q))⁻¹) • X.vertex j := by
    funext q
    simp [westField,unit]
  rw [he]
  exact rescale_forms hb hc.fun_neg hv hw (inv_ne_zero hi) (neg_ne_zero.mpr (inv_ne_zero hj)) F


end Cut
end System
end STLC3
