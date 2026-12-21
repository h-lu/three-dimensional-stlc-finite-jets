/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Moving
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open Asymptotics

namespace SecondOrder

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

lemma leading {f : ℝ → H} (hf : AnalyticAt ℝ f 0) (hd : HasDerivAt f 0 0) :
    ∃ u, Leading 2 (fun t => f t - f 0) u ∧ deriv (deriv f) 0 = (2:ℝ) • u := by
  obtain ⟨u,hu⟩ := (Leading.of_deriv (hf.fun_sub analyticAt_const)
    (sub_self _) (hd.sub_const (f 0))).upgrade
  refine ⟨u,hu,?_⟩
  obtain ⟨g,_,hg,he⟩ := hu.deriv.deriv
  have h := he.self_of_nhds
  simpa only [deriv_sub_const,pow_zero,one_smul,hg,Nat.cast_zero,Nat.cast_one,zero_add,
    one_add_one_eq_two] using h

lemma stationary_bound {x : ℝ → H} (hx : AnalyticAt ℝ x 0) (hd : HasDerivAt x 0 0) :
    (fun t => x t - x 0) =O[𝓝 (0:ℝ)] (fun t => t^2) := by
  obtain ⟨_,hl,_⟩ := leading hx hd
  obtain ⟨C,_,hc⟩ := hl.bound
  exact IsBigO.of_bound C (by simpa only [Real.norm_eq_abs,abs_pow] using hc)

/-- Second order necessary condition along an analytic path with zero
first derivative in the observed coordinates. The outer function U only
needs a first derivative at the observed point. -/
theorem lower {x : ℝ → H} {g : ℝ → ℝ} {U : H → ℝ} {L : H →L[ℝ] ℝ}
    (hx : AnalyticAt ℝ x 0) (hg : AnalyticAt ℝ g 0) (hd : HasDerivAt x 0 0)
    (hU : HasFDerivAt U L (x 0)) (hm : IsLocalMin (fun t => g t - U (x t)) 0) :
    0 ≤ deriv (deriv (fun t => g t - L (x t))) 0 := by
  have h₁ : HasDerivAt (fun t => g t - U (x t)) (deriv g 0 - L 0) 0 :=
    hg.differentiableAt.hasDerivAt.sub (hU.comp_hasDerivAt _ hd)
  have h₀ : deriv g 0 - L 0 = 0 := h₁.deriv.symm.trans hm.deriv_eq_zero
  have h₂ : HasDerivAt (fun t => g t - L (x t)) 0 0 := by
    have hh : HasDerivAt (fun t => g t - L (x t)) (deriv g 0 - L 0) 0 :=
      hg.differentiableAt.hasDerivAt.sub (L.hasFDerivAt.comp_hasDerivAt _ hd)
    rwa [h₀] at hh
  obtain ⟨u,hu,he⟩ := leading (f := fun t => g t - L (x t)) (hg.fun_sub ((L.analyticAt _).comp hx)) h₂
  rw [he,smul_eq_mul]
  have herr := (hU.isLittleO.comp_tendsto hx.continuousAt.tendsto).trans_isBigO
    (stationary_bound hx hd)
  have ht := hu.scaled.sub (herr.tendsto_inv_smul_nhds_zero.mono_left nhdsWithin_le_nhds)
  rw [sub_zero] at ht
  apply mul_nonneg (by norm_num)
  apply ge_of_tendsto ht
  filter_upwards [show ∀ᶠ t in 𝓝[>] (0:ℝ), g 0 - U (x 0) ≤ g t - U (x t)
    from (show ∀ᶠ t in 𝓝 (0:ℝ), g 0 - U (x 0) ≤ g t - U (x t) from hm).filter_mono
      nhdsWithin_le_nhds] with t ht'
  simp only [Function.comp_apply,smul_eq_mul,map_sub,← mul_sub]
  exact mul_nonneg (by positivity) (by linarith)


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p v : E}

def hessian (f : E → ℝ) (p : E) := fderiv ℝ (fderiv ℝ f) p

lemma along (p v : E) (t : ℝ) : HasDerivAt (fun s : ℝ => p + s • v) v t := by
  have h := ((hasDerivAt_id' t).smul_const v).const_add p
  rwa [one_smul] at h

lemma along_tendsto (p v : E) :
    Tendsto (fun s : ℝ => p + s • v) (𝓝 0) (𝓝 p) := by
  simpa using (along p v 0).continuousAt.tendsto

omit [CompleteSpace H] in
lemma along_analytic {f : E → H} (hf : AnalyticAt ℝ f p) (v : E) :
    AnalyticAt ℝ (fun t : ℝ => f (p + t • v)) 0 :=
  (show AnalyticAt ℝ f (p + (0:ℝ) • v) by simpa).comp
    (f := fun t : ℝ => p + t • v) (x := 0)
    (analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const))

omit [CompleteSpace H] in
lemma along_deriv {f : E → H} (hf : AnalyticAt ℝ f p) (v : E) :
    HasDerivAt (fun t : ℝ => f (p + t • v)) (fderiv ℝ f p v) 0 :=
  (show HasFDerivAt f (fderiv ℝ f p) (p + (0:ℝ) • v) by
    simpa using hf.differentiableAt.hasFDerivAt).comp_hasDerivAt _ (along p v 0)

lemma along_affine {f : E → ℝ} (hf : AnalyticAt ℝ f p) (v : E) (a b : ℝ) :
    deriv (deriv (fun t : ℝ => f (p + t • v) + (a+t*b))) 0 = hessian f p v v := by
  have he : deriv (fun t : ℝ => f (p + t • v) + (a+t*b)) =ᶠ[𝓝 0]
      fun t => fderiv ℝ f (p + t • v) v + b := by
    filter_upwards [(along_tendsto p v).eventually hf.eventually_analyticAt] with t ht
    have h₁ := ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t (along p v t)
    have h₂ := ((hasDerivAt_id' t).mul_const b).const_add a
    rw [one_mul] at h₂
    exact (h₁.add h₂).deriv
  rw [he.deriv_eq]
  have h := ((along_deriv hf.fderiv v).clm_apply (hasDerivAt_const (0:ℝ) v)).add_const b
  simp only [map_zero,add_zero] at h
  exact h.deriv

end SecondOrder
end STLC3
