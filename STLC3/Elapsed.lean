/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowAtlas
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

namespace CutField
variable (H : Transit X J i)

def elapsed (x : State) := -H.time (x,-J x)

lemma elapsed_an : AnalyticAt ℝ (elapsed H) 0 :=
  (H.analytic.comp_of_eq (analyticAt_id.prod (J.analyticAt _).fun_neg)
    (by ext <;> simp)).fun_neg

lemma elapsed_zero : elapsed H 0 = 0 := by
  rw [elapsed,map_zero,neg_zero,show ((0:State),(0:ℝ)) = 0 from rfl,H.zero,neg_zero]

lemma elapsed_shift : ∀ᶠ p in 𝓝 (0:ℝ × State),
    elapsed H (flow X i p.2 p.1) = elapsed H p.2+p.1 := by
  let V := fun p : ℝ × State => flow X i p.2 p.1
  let τ := fun p => H.time (V p,-J (V p))
  have hv : Tendsto V (𝓝 0) (𝓝 0) := X.evolve_tendsto (corner_cube i)
  have ht : Tendsto τ (𝓝 0) (𝓝 0) :=
    H.time_limit.comp ((Transit.foot_param (L := J)).comp hv)
  have ha : Tendsto (fun p => (p.1,τ p,p.2)) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.prodMk_nhds (ht.prodMk_nhds continuousAt_snd.tendsto)
  have hb : Tendsto (fun p => (p.2,p.1+τ p)) (𝓝 0) (𝓝 0) :=
    continuousAt_snd.tendsto.prodMk_nhds (by simpa using continuousAt_fst.tendsto.add ht)
  filter_upwards [ha.eventually (X.evolve_add (corner_cube i)),hb.eventually H.recover,
    hv.eventually H.foot_section] with p he hr hz
  change X.evolve (corner_cube i) (p.1+τ p) p.2 = H.foot (V p) at he
  change H.time (p.2,J (X.evolve (corner_cube i) (p.1+τ p) p.2) - J p.2) = p.1+τ p at hr
  rw [he,hz,zero_sub] at hr
  change -τ p = -H.time (p.2,-J p.2)+p.1
  linarith

lemma elapsed_rate : ∀ᶠ x in 𝓝 (0:State), rate X i (elapsed H) x = 1 := by
  have ht : Tendsto (fun x : State => ((0:ℝ),x)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [(elapsed_an H).eventually_analyticAt,X.evolve_deriv_zero (corner_cube i),
    X.evolve_zero_time,ht.eventually (elapsed_shift H).eventually_nhds]
      with x ha hd hx he
  have hv : Tendsto (fun t : ℝ => (t,x)) (𝓝 0) (𝓝 (0,x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hz : flow X i x 0 = x := hx _
  have h₁ : HasFDerivAt (elapsed H) (fderiv ℝ (elapsed H) x) (flow X i x 0) :=
    hz.symm ▸ ha.differentiableAt.hasFDerivAt
  have h₂ := h₁.comp_hasDerivAt (f := flow X i x) 0 hd
  exact h₂.unique (((hasDerivAt_id' (0:ℝ)).const_add (elapsed H x)).congr_of_eventuallyEq
    (hv.eventually he))

lemma elapsed_flat (hp : J p = 0) : fderiv ℝ (elapsed H) 0 p = 0 := by
  have hd : HasDerivAt (fun t : ℝ => t • p) p 0 := by simpa using (hasDerivAt_id' (0:ℝ)).smul_const p
  have ht := hd.continuousAt.tendsto
  rw [zero_smul] at ht
  have he : ∀ᶠ t in 𝓝 (0:ℝ), elapsed H (t • p) = 0 := by
    filter_upwards [ht.eventually H.time_zero] with t h
    simp [elapsed,hp,h]
  have h₀ : HasFDerivAt (elapsed H) (fderiv ℝ (elapsed H) 0) ((0:ℝ) • p) := by
    rw [zero_smul]
    exact (elapsed_an H).differentiableAt.hasFDerivAt
  exact (h₀.comp_hasDerivAt (f := fun t : ℝ => t • p) 0 hd).unique
    ((hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq
      (show elapsed H ∘ (fun t : ℝ => t • p) =ᶠ[𝓝 0] fun _ => 0 from he))

end CutField
end MonotoneChart
end STLC3
