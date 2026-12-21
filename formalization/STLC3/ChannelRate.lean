/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastChannel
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

variable {Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

variable {s : ℝ} {n₀ k l : ℕ} {P : ℝ → State}

namespace Channel
variable (D : Channel F X i)

lemma coordinate_rate (f : State → ℝ) :
    ∀ᶠ q in 𝓝 (0:State), rate X i f q =
      rate X i D.Y.T q * gradient D.I (D.Y.read q) (fderiv ℝ f q) (1,0,0) := by
  filter_upwards [D.inv.pulls,D.axis.stationary D.Y.axis,D.level.stationary D.Y.height]
    with q hp ha hz
  have h := hp (fderiv ℝ f q) (X.vertex i q)
  unfold rate at ha hz
  rw [ha,hz,gradient_eval,zero_mul,zero_mul,add_zero,add_zero] at h
  exact h

lemma core_rate (hf : AnalyticAt ℝ f 0) :
    ∀ᶠ x in 𝓝 (0:ℝ), rate X i f (D.core x) =
      rate X i D.Y.T (D.core x) * deriv (f ∘ D.core) x := by
  have ht : Tendsto (fun x : ℝ => (x,(0:ℝ),(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds)
  filter_upwards [D.core_limit.eventually (D.coordinate_rate f),
    D.core_limit.eventually hf.eventually_analyticAt,ht.eventually D.inv.sections]
    with x hx ha hi
  have hg := hi.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f := fun t : ℝ => (t,(0:ℝ),(0:ℝ))) x ((hasDerivAt_id' x).prodMk
      ((hasDerivAt_const x 0).prodMk (hasDerivAt_const x 0)))
  have hd := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := D.core) x hg
  have he : D.Y.read (D.core x) = (x,0,0) := hi.hit
  rw [hx,he,hd.deriv]
  rfl

lemma core_order (hf : AnalyticAt ℝ f 0) {c : ℝ}
    (hh : Leading (k+1) (f ∘ D.core) c) :
    Leading k (fun x => rate X i f (D.core x))
      (rate X i D.Y.T 0 * (((k:ℝ)+1)*c)) := by
  have hv := (rate_analytic X i D.Y.time).comp_of_eq D.core_analytic D.core_zero
  have he := (Leading.of_analytic hv).smul hh.deriv
  rw [zero_add,Function.comp_apply,D.core_zero,smul_eq_mul,smul_eq_mul] at he
  exact he.congr ((D.core_rate hf).mono fun _ hx => hx.symm)

lemma coord_near : ∀ᶠ w in 𝓝 (0:Space), 0 < rate X i D.Y.T (D.I w) :=
  D.inv.tends.eventually ((rate_analytic X i D.Y.time).continuousAt.eventually_const_lt D.fast)

end Channel
end MonotoneChart
end STLC3
