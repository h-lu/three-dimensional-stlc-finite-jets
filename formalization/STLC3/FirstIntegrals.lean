/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DualTrial
public import STLC3.Foot
public import STLC3.FastTurn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular
variable {m : ℕ} {X : System m} {i j : Label m} {x y p q : State}
  {a t r z b d u v C M D : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B H h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {A Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {T U φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

namespace CutField
variable (D : Transit X J i)

def constant (L : Axis) := L ∘ D.foot

lemma analytic (L : Axis) : AnalyticAt ℝ (constant D L) 0 :=
  (L.analyticAt _).comp D.foot_regular

@[simp] lemma zero (L : Axis) : constant D L 0 = 0 := by simp [constant]

lemma integral (L : Axis) : Integral X i (constant D L) := by
  have ht : Tendsto (fun p : ℝ × State => (p.2,p.1)) (𝓝 0) (𝓝 0) :=
    continuousAt_snd.tendsto.prodMk_nhds continuousAt_fst.tendsto
  have hv : Tendsto (fun p : ℝ × State =>
      (p.2,J (X.evolve (corner_cube i) p.1 p.2) - J p.2)) (𝓝 0) (𝓝 0) := by
    have h : Tendsto J (𝓝 0) (𝓝 0) := by simpa using J.continuous.tendsto 0
    have he := (h.comp (X.evolve_tendsto (corner_cube i))).sub
      (h.comp (continuousAt_snd (p := (0:ℝ × State))).tendsto)
    rw [sub_zero] at he
    exact continuousAt_snd.tendsto.prodMk_nhds he
  unfold Integral
  filter_upwards [ht.eventually D.recover,hv.eventually D.foot_const] with p hp he
  rw [Transit.flow,hp] at he
  exact congrArg L he

lemma differential (h : L₁ (X.vertex i 0) = 0) :
    HasFDerivAt (constant D L₁) L₁ 0 := by
  have hc := analytic D L₁
  have hz := ((integral D L₁).stationary hc).self_of_nhds
  have hh := (L₁.hasFDerivAt (x := D.foot 0)).comp 0 D.foot_regular.differentiableAt.hasFDerivAt
  have he : fderiv ℝ (constant D L₁) 0 = L₁ := by
    apply ContinuousLinearMap.ext
    intro p
    let a := J p / J (X.vertex i 0)
    have hv : J (p - a • X.vertex i 0) = 0 := by
      rw [map_sub,map_smul,smul_eq_mul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ D.moves).symm
    have hw : fderiv ℝ (constant D L₁) 0 (p - a • X.vertex i 0) =
        L₁ (p - a • X.vertex i 0) := by
      rw [hc.differentiableAt.hasFDerivAt.unique hh,ContinuousLinearMap.comp_apply,D.foot_deriv hv]
    unfold rate at hz
    rwa [map_sub,map_smul,hz,smul_zero,sub_zero,map_sub,map_smul,h,smul_zero,sub_zero] at hw
  have hd := hc.differentiableAt.hasFDerivAt
  rwa [he] at hd

end CutField

lemma Integral.reverse (h : Integral X i f) : Integral X.opposite i (-f) := by
  have ht : Tendsto (fun p : ℝ × State => (-p.1,p.2)) (𝓝 0) (𝓝 0) := by
    simpa using! (show ContinuousAt (fun p : ℝ × State => (-p.1,p.2)) 0 by fun_prop).tendsto
  unfold Integral
  filter_upwards [X.opposite_evolve (corner_cube i),ht.eventually h] with p he hh
  simp only [Pi.neg_apply,flow,he]
  exact congrArg Neg.neg hh

end MonotoneChart
end STLC3
