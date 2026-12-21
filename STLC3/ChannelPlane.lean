/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FiniteMenus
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
  {a t r z b d u v C M : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B h : ℝ → ℝ}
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

variable {v w₁ : State} {W₁ : Field}

def screen : Space →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (basis 0) +
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (basis 1)

lemma screen_eq (w : Space) : screen w = w.1 • basis 0 + w.2.1 • basis 1 := rfl

lemma screen_det (w v : Space) :
    det (screen w) (screen v) = w.1*v.2.1-w.2.1*v.1 := by
  simp [screen_eq,det,basis]

def proj (q : State) : Projector := screen.comp (fderiv ℝ D.Y.read q)

lemma proj_zero (v : State) : D.proj 0 v = screen (D.L v) := by
  rw [proj,D.inv.forward.fderiv]
  rfl

lemma proj_up : D.proj 0 (F.point 0 1) = 0 := by
  simp [D.proj_zero,D.up,screen_eq]

lemma proj_ne : Turn.area F (D.proj 0) ≠ 0 := by
  let u := D.L.symm (1,0,0)
  let v := D.L.symm (0,1,0)
  have h := project_det (n := F.Z) (F.Z_point 0 1) (D.proj 0) u v
  rw [restrict_eq D.proj_up,← Turn.area,D.proj_up,D.proj_zero,D.proj_zero,screen_det] at h
  intro he
  simp [u,v,he,det] at h

lemma proj_limit : ContinuousAt D.proj 0 :=
  continuousAt_const.clm_comp D.Y.analytic.fderiv.continuousAt

lemma proj_eval : ∀ᶠ p in 𝓝 (0:State), ∀ v,
    D.proj p v = screen (fderiv ℝ D.Y.T p v,fderiv ℝ D.Y.A p v,fderiv ℝ D.Y.Z p v) := by
  filter_upwards [D.Y.time.eventually_analyticAt,D.Y.axis.eventually_analyticAt,
    D.Y.height.eventually_analyticAt] with p ht ha hz v
  have hh := ht.differentiableAt.hasFDerivAt.prodMk
    (ha.differentiableAt.hasFDerivAt.prodMk hz.differentiableAt.hasFDerivAt)
  change HasFDerivAt D.Y.read _ p at hh
  rw [proj,hh.fderiv]
  rfl

lemma proj_jacobian (h : AnalyticAt ℝ Q 0) (hz : Q 0 = 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ V : Field, det (D.proj (Q s) (radial Q s))
      (D.proj (Q s) (V (Q s))) = D.jacobian Q V s := by
  have ht := h.continuousAt.tendsto
  rw [hz] at ht
  filter_upwards [ht.eventually D.proj_eval,Twin.chain h hz D.Y.time,
    Twin.chain h hz D.Y.axis] with s he hh ha V
  rw [he,he,screen_det,hh,ha]
  rfl

lemma jacobian_neg (h : AnalyticAt ℝ Q 0) (hz : Q 0 = 0) (ha : Dial (D.Y.A ∘ Q)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), D.jacobian Q (X.vertex i) s < 0 := by
  have ht := h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [hz] at ht
  filter_upwards [ht.eventually (D.axis.stationary D.Y.axis),ha.radial_pos,
    ht.eventually ((rate_analytic X i D.Y.time).continuousAt.eventually_const_lt D.fast)]
    with s hs hp hh
  change 0 < D.axial (X.vertex i) (Q s) at hh
  change D.transverse (X.vertex i) (Q s) = 0 at hs
  rw [jacobian,hs,mul_zero,sub_neg]
  exact mul_pos hp hh

end Channel
end MonotoneChart
end STLC3
