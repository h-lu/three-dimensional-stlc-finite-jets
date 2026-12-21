/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastValid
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


lemma pull (D : Channel F X i) : ∀ᶠ w in 𝓝 (0:Space), ∀ q : State,
    fderiv ℝ D.I w (fderiv ℝ D.Y.T (D.I w) q,
      fderiv ℝ D.Y.A (D.I w) q,fderiv ℝ D.Y.Z (D.I w) q) = q := by
  filter_upwards [D.inv.hit,D.inv.tends.eventually D.inv.pulls] with w he hp q
  unfold Pulls at hp
  rw [he] at hp
  ext j
  exact (hp (EuclideanSpace.proj j) q).symm

structure InBox (D : Channel F X i) (v : Input m) (B δ r : ℝ) (w : Space) : Prop where
  regular : DifferentiableAt ℝ D.I w
  first : fderiv ℝ D.I w (1,0,0) = X.vertex i (D.I w)
  second : fderiv ℝ D.I w (D.longitudinal v w,D.pair v w) = X.velocity v (D.I w)
  time : ‖fderiv ℝ D.I w (0,1,0)‖ ≤ B
  up : ‖fderiv ℝ D.I w (0,0,1)-F.point 0 1‖ ≤ δ
  lower : ‖w‖ ≤ B*‖D.I w‖
  small : ‖D.I w‖ < r

lemma in_box (hs : D.Straight) (v : Input m) (hδ : 0 < δ) (hr : 0 < r) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ w in 𝓝 (0:Space), InBox D v B δ r w := by
  obtain ⟨C,hC,hc⟩ := linear_at_zero D.Y.analytic D.Y.zero
  have ht : AnalyticAt ℝ (fun w => fderiv ℝ D.I w (0,1,0)) 0 :=
    analytic_eval D.inv.regular.fderiv analyticAt_const
  have hu : AnalyticAt ℝ (fun w => fderiv ℝ D.I w (0,0,1)) 0 :=
    analytic_eval D.inv.regular.fderiv analyticAt_const
  have hl := hu.continuousAt.tendsto
  rw [D.inv.differential.fderiv,ContinuousLinearEquiv.coe_coe,← D.up,D.L.symm_apply_apply,D.up] at hl
  let B := max C (‖fderiv ℝ D.I 0 (0,1,0)‖+1)
  refine ⟨B,lt_max_of_lt_left hC,?_⟩
  filter_upwards [D.inv.regular.eventually_analyticAt,pull D,D.inv.tends.eventually hs,
    D.inv.tends.eventually (D.axis.stationary D.Y.axis),D.inv.tends.eventually
      (D.level.stationary D.Y.height),ht.continuousAt.tendsto.norm.eventually_le_const
      (lt_add_one _),Metric.tendsto_nhds.mp hl δ hδ,D.inv.hit,D.inv.tends.eventually hc,
      Metric.tendsto_nhds.mp D.inv.tends r hr] with w ha hp h₁ h₂ h₃ h₄ h₅ he h₆ h₇
  rw [he] at h₆
  rw [dist_eq_norm] at h₅
  rw [dist_zero_right] at h₇
  refine ⟨ha.differentiableAt,?_,hp _,h₄.trans (le_max_right _ _),h₅.le,h₆.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),h₇⟩
  have hh := hp (X.vertex i (D.I w))
  unfold rate at h₁ h₂ h₃
  rwa [h₁,h₂,h₃] at hh

end Short
end Channel
end MonotoneChart
end STLC3
