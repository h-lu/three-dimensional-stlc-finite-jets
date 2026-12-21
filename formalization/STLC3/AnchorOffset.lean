/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.IndependentSource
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

variable {τ : ℝ → ℝ} {d₀ : ℕ}

structure Offset (F : Frame) (X : System m) (i : Label m) (Q : ℝ → State)
    (b : ℝ) where
  arc : AnalyticAt ℝ Q 0
  start : Q 0 = 0
  τ : ℝ → ℝ
  regular : AnalyticAt ℝ τ 0
  zero : τ 0 = 0
  d : ℕ
  pos : 0 < d
  u : State
  leading : Leading d (Turn.offset Q X i τ) u
  plane : F.P u ≠ 0
  ortho : dot (F.P (X.vertex i 0)) (F.P u) = 0
  height : |F.Z u| ≤ 2*b*‖F.P u‖

namespace Offset
variable (O : Offset F X i Q b)

lemma eval (ha : AnalyticAt ℝ f 0) (hz : f 0 = 0) (hi : Integral X i f) :
    Leading O.d (f ∘ Q) (fderiv ℝ f 0 O.u) := by
  have ht := O.regular.continuousAt.tendsto
  rw [O.zero] at ht
  have hv : Tendsto (fun s => (O.τ s,(0:State))) (𝓝 0) (𝓝 0) := ht.prodMk_nhds tendsto_const_nhds
  apply (Leading.difference (a := Q) (b := Turn.axis X i O.τ) O.leading ha O.arc
    (axis_analytic X i O.regular O.zero) O.start (axis_zero X i O.zero)).congr
  filter_upwards [hv.eventually hi] with s hs
  change f (Turn.axis X i O.τ s) = f 0 at hs
  rw [hs,hz,sub_zero]
  rfl

lemma area_ne (he : F.P (X.vertex i 0) ≠ 0) : area F O.u (X.vertex i 0) ≠ 0 := by
  apply abs_pos.mp
  rw [area,perpend O.ortho]
  exact mul_pos (norm_pos_iff.mpr O.plane) (norm_pos_iff.mpr he)

lemma sweep : Leading O.d (fun s => area F (radial Q s) (X.vertex i (Q s)))
    ((O.d:ℝ) * area F O.u (X.vertex i 0)) := by
  have hl := drift_leading O.arc O.start O.regular O.zero O.leading O.pos
  obtain ⟨p,hp,h₀,he⟩ := hl
  let g := fun s => area F (p s) (X.vertex i (Q s))
  have hg : AnalyticAt ℝ g 0 := det_analytic ((F.P.analyticAt _).comp hp)
    ((F.P.analyticAt _).comp ((X.velocity_analytic (corner i)).comp_of_eq O.arc O.start))
  refine ⟨g,hg,?_,?_⟩
  · simp only [g,area,O.start,h₀,map_smul,Turn.det_scale]
  filter_upwards [he] with s hs
  change area F (radial Q s) (X.vertex i (Q s)) = s^O.d • area F (p s) (X.vertex i (Q s))
  rw [smul_eq_mul,area,area,← Turn.det_scale,← map_smul,← hs,drift,map_sub,map_smul,det_swap _ (_ - _),det_sub,det_mul,det_self,mul_zero,sub_zero,det_swap (F.P (radial Q s)),neg_neg]

end Offset
end MonotoneChart
end STLC3
