/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ChannelAxis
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

variable {D : Channel F X i} {V : Channel F X j}

namespace Twin

variable {c e : ℝ}

lemma chain (hq : AnalyticAt ℝ Q 0) (hz : Q 0 = 0) (hf : AnalyticAt ℝ f 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), fderiv ℝ f (Q s) (radial Q s) = radial (f ∘ Q) s := by
  have ht := hq.continuousAt.tendsto
  rw [hz] at ht
  filter_upwards [ht.eventually hf.eventually_analyticAt,hq.eventually_analyticAt] with s hf hq
  rw [radial,radial,map_smul,
    (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt s hq.differentiableAt.hasDerivAt).deriv]

lemma orientation (h : Twin D V) (O : Offset F X j Q b) (ha : Dial (V.Y.A ∘ Q)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < D.jacobian Q (X.vertex j) s := by
  have hv := V.offset_pos O ha
  have hz := (V.axis.stationary V.Y.axis).self_of_nhds
  unfold rate at hz
  rw [h.cancel,neg_apply,neg_eq_zero] at hz
  have hx : 0 < rate X j D.Y.T 0 := by rw [h.same]; exact V.fast
  have ht : fderiv ℝ D.Y.A 0 O.u < 0 := by rw [h.cancel,neg_apply] at hv; exact neg_pos.mp hv
  have hr := drift_leading O.arc O.start O.regular O.zero O.leading O.pos
  have h₁ := hr.clm (D.Y.time.fderiv.comp_of_eq O.arc O.start)
  have h₂ := hr.clm (D.Y.axis.fderiv.comp_of_eq O.arc O.start)
  have hu := Leading.of_analytic ((rate_analytic X j D.Y.time).comp_of_eq O.arc O.start)
  have hw := Leading.of_analytic ((rate_analytic X j D.Y.axis).comp_of_eq O.arc O.start)
  have hl := (hw.smul h₁).sub (hu.smul h₂)
  simp only [Function.comp_apply,O.start,map_smul,smul_eq_mul,
    show rate X j D.Y.A 0 = 0 from hz,zero_mul,zero_sub] at hl
  have hp : 0 < (O.d:ℝ) := by exact_mod_cast O.pos
  have he := hl.pos (neg_pos.mpr (mul_neg_of_pos_of_neg hx (mul_neg_of_pos_of_neg hp ht)))
  filter_upwards [he,(chain O.arc O.start D.Y.time).filter_mono nhdsWithin_le_nhds,
    (chain O.arc O.start D.Y.axis).filter_mono nhdsWithin_le_nhds] with s hs hh ha
  simp only [drift,map_sub,map_smul,smul_eq_mul,hh,ha,rate] at hs
  unfold Channel.jacobian Channel.transverse Channel.axial Channel.component
  linarith only [hs]

end Twin
end MonotoneChart
end STLC3
