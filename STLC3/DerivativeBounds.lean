/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Evolution
public import STLC3.Implicit
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Parameter
variable {U H : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

def D (f : U × State → H) (p : U × State) := fderiv ℝ (fun x => f (p.1,x)) p.2

lemma derivative_analytic {f : U × State → H} (h : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (D f) 0 := by
  let L := ContinuousLinearMap.inr ℝ U State
  let C := (ContinuousLinearMap.compL ℝ State (U × State) H).flip L
  apply ((C.analyticAt _).comp h.fderiv).congr
  filter_upwards [h.eventually_analyticAt] with p hp
  have hL : HasFDerivAt (fun x : State => (p.1,x)) L p.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  exact (hp.differentiableAt.hasFDerivAt.comp _ hL).fderiv.symm

lemma first_bound {f : U × State → H} (h : AnalyticAt ℝ f 0) {a : H}
    (hz : ∀ᶠ x in 𝓝 (0:State), f (0,x) = a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (0 : U × State), ‖f p - a‖ ≤ C * ‖p.1‖ := by
  obtain ⟨b,S,hS,hb⟩ := h.contDiffAt.exists_lipschitzOnWith
  have ht : Tendsto (fun p : U × State => ((0:U),p.2)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds continuousAt_snd.tendsto
  refine ⟨b+1,by positivity,?_⟩
  filter_upwards [hS,ht.eventually hS,continuousAt_snd.tendsto.eventually hz] with p hp hp' hx
  have he : ‖p - ((0:U),p.2)‖ ≤ ‖p.1‖ := by simp [Prod.norm_def]
  rw [← hx]
  exact (hb.norm_sub_le_of_le hp hp' he).trans (by linarith [norm_nonneg p.1])

end Parameter

/-- Operator norm bounds for the first derivative and the curried Hessian. -/
structure FlowEstimate (f : State → State) (a : State) (K : ℝ) : Prop where
  analytic : AnalyticAt ℝ f a
  first : ‖fderiv ℝ f a - ContinuousLinearMap.id ℝ State‖ ≤ K
  second : ‖fderiv ℝ (fderiv ℝ f) a‖ ≤ K

lemma FlowEstimate.mono {f : State → State} {a : State} {K L : ℝ}
    (h : FlowEstimate f a K) (hl : K ≤ L) : FlowEstimate f a L :=
  ⟨h.analytic,h.first.trans hl,h.second.trans hl⟩

namespace Parameter

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

theorem estimate {f : U × State → State} (hf : AnalyticAt ℝ f 0)
    (h₀ : ∀ᶠ x in 𝓝 (0:State), f (0,x) = x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (0 : U × State),
      FlowEstimate (fun x => f (p.1,x)) p.2 (C * ‖p.1‖) := by
  have h₁ : ∀ᶠ x in 𝓝 (0:State), D f (0,x) = ContinuousLinearMap.id ℝ State := by
    filter_upwards [h₀.eventually_nhds] with x hx
    have he : (fun x => f (0,x)) =ᶠ[𝓝 x] id := hx
    exact he.fderiv_eq.trans fderiv_id
  have h₂ : ∀ᶠ x in 𝓝 (0:State), D (D f) (0,x) = 0 := by
    filter_upwards [h₁.eventually_nhds] with x hx
    have he : (fun x => D f (0,x)) =ᶠ[𝓝 x] (fun _ => ContinuousLinearMap.id ℝ State) := hx
    exact he.fderiv_eq.trans (hasFDerivAt_const _ _).fderiv
  obtain ⟨C,hC,hc⟩ := first_bound (derivative_analytic hf) h₁
  obtain ⟨B,hB,hb⟩ := first_bound (derivative_analytic (derivative_analytic hf)) h₂
  refine ⟨max C B,lt_max_of_lt_left hC,?_⟩
  filter_upwards [hf.eventually_analyticAt,hc,hb] with p hp hp' hp''
  rw [sub_zero] at hp''
  exact ⟨hp.comp (f := fun x => (p.1,x)) (analyticAt_const.prod analyticAt_id),
    hp'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    hp''.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

end Parameter
end STLC3
