/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TransitLaw
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Division
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

lemma quotient {f g : ℝ → G} (hg : AnalyticAt ℝ g 0)
    (he : ∀ᶠ t in 𝓝 0, f t - f 0 = t • g t) :
    deriv f 0 = g 0 ∧ deriv (deriv f) 0 = (2:ℝ) • deriv g 0 := by
  have hd : ∀ᶠ t in 𝓝 0, deriv f t = t • deriv g t + g t := by
    filter_upwards [hg.eventually_analyticAt,he.eventually_nhds] with t ha ht
    have hh : HasDerivAt f (t • deriv g t + (1:ℝ) • g t) t := by
      apply (((hasDerivAt_id' t).fun_smul ha.differentiableAt.hasDerivAt).add_const
        (f 0)).congr_of_eventuallyEq
      exact ht.mono fun _ h => sub_eq_iff_eq_add.mp h
    simpa using hh.deriv
  refine ⟨by simpa using hd.self_of_nhds,?_⟩
  have h := (((hasDerivAt_id' (0:ℝ)).fun_smul
    hg.deriv.differentiableAt.hasDerivAt).add hg.differentiableAt.hasDerivAt)
  simpa [two_smul] using (h.congr_of_eventuallyEq hd).deriv

omit [NormedSpace ℝ E] in
lemma slice {P : E × ℝ → Prop} (he : ∀ᶠ z in 𝓝 0, P z) :
    ∀ᶠ q in 𝓝 0, ∀ᶠ t in 𝓝 (0:ℝ), P (q,t) := by
  have ht : Tendsto (fun q : E => (q,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually he.eventually_nhds] with q hq
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hq

lemma slice_analytic {f : E × ℝ → G} (hf : AnalyticAt ℝ f 0) :
    ∀ᶠ q in 𝓝 0, AnalyticAt ℝ (fun t => f (q,t)) 0 := by
  filter_upwards [slice hf.eventually_analyticAt] with q hq
  exact hq.self_of_nhds.comp (f := fun t => (q,t)) (analyticAt_const.prod analyticAt_id)

theorem taylor {f : E × ℝ → G} (hf : AnalyticAt ℝ f 0) :
    ∃ g : E × ℝ → G, AnalyticAt ℝ g 0 ∧
      (∀ᶠ z in 𝓝 0, f z - f (z.1,0) = z.2 • g z) ∧
      (∀ᶠ q in 𝓝 0, deriv (fun t => f (q,t)) 0 = g (q,0) ∧
        deriv (deriv (fun t => f (q,t))) 0 = (2:ℝ) • deriv (fun t => g (q,t)) 0) := by
  have h₀ : AnalyticAt ℝ (fun z : E × ℝ => f (z.1,0)) 0 :=
    hf.comp (f := fun z : E × ℝ => (z.1,0)) ((analytic_fst _).prod analyticAt_const)
  obtain ⟨g,hg,_,he⟩ := last (hf.fun_sub h₀) (Eventually.of_forall fun _ => sub_self _)
  refine ⟨g,hg,he,?_⟩
  filter_upwards [slice_analytic hg,slice he] with q ha hh
  exact quotient (f := fun t => f (q,t)) ha hh

omit [CompleteSpace G] in
lemma split_deriv {f : E × ℝ → G} {g : E → G} {x : E}
    (hf : AnalyticAt ℝ f (x,0)) (hg : ∀ᶠ q in 𝓝 x, f (q,0) = g q) (v : E) (t : ℝ) :
    fderiv ℝ f (x,0) (v,t) = fderiv ℝ g x v + t • deriv (fun s => f (x,s)) 0 := by
  have hd := hf.differentiableAt.hasFDerivAt
  have h := hd.comp (f := fun z => (z,(0:ℝ))) x
    ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
  have h₁ : fderiv ℝ g x v = fderiv ℝ f (x,0) (v,0) := by
    rw [(h.congr_of_eventuallyEq (Filter.EventuallyEq.symm hg)).fderiv]
    rfl
  have h₂ : deriv (fun s => f (x,s)) 0 = fderiv ℝ f (x,0) (0,1) :=
    (hd.comp_hasDerivAt (f := fun s => (x,s)) 0
      (HasDerivAt.prodMk (hasDerivAt_const (0:ℝ) x) (hasDerivAt_id' (0:ℝ)))).deriv
  rw [h₁,h₂,← map_smul,← map_add]
  simp

end Division

end STLC3
