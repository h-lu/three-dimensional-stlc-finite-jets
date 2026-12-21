/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LargeSet
public import STLC3.Division
public import STLC3.Implicit
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Param

variable {A B H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {s : Set A} {a : A} {b : B}

omit [NormedSpace ℝ A] [NormedSpace ℝ H] in
lemma dense_zero {g : A → H} (hs : closure s ∈ 𝓝 a)
    (hc : ∀ᶠ p in 𝓝 a, ContinuousAt g p)
    (hz : ∀ p ∈ s, g p = 0) : ∀ᶠ p in 𝓝 a, g p = 0 := by
  filter_upwards [hs,hc] with p hp he
  by_contra hn
  obtain ⟨q,hq,hq'⟩ := mem_closure_iff_frequently.mp hp |>.and_eventually
    (he.eventually_ne hn) |>.exists
  exact hq' (hz q hq)

lemma analytic_zero [CompleteSpace H] {g : A → H} (hs : closure s ∈ 𝓝 a)
    (hg : AnalyticAt ℝ g a) (hz : ∀ p ∈ s, g p = 0) : ∀ᶠ p in 𝓝 a, g p = 0 :=
  dense_zero hs (hg.eventually_analyticAt.mono (fun _ h => h.continuousAt)) hz

/-- Division by the last real coordinate at an arbitrary base point. -/
lemma divide [CompleteSpace H] {g : A × ℝ → H} (hg : AnalyticAt ℝ g (a,0))
    (he : ∀ᶠ p in 𝓝 a, g (p,0) = 0) :
    ∃ G : A × ℝ → H, AnalyticAt ℝ G (a,0) ∧
      ∀ᶠ z in 𝓝 (a,(0:ℝ)), g z = z.2 • G z := by
  let F := fun z : A × ℝ => (a + z.1,z.2)
  have hf : AnalyticAt ℝ F 0 :=
    (analyticAt_const.fun_add (analytic_fst _)).prod (analytic_snd _)
  have hf₀ : F 0 = (a,0) := by simp [F]
  have hh := (show AnalyticAt ℝ g (F 0) by rwa [hf₀]).comp hf
  have hh' : Tendsto (fun p => a+p) (𝓝 (0:A)) (𝓝 a) := by
    simpa using (show ContinuousAt (fun p => a+p) 0 by fun_prop).tendsto
  obtain ⟨u,hu,_,he'⟩ := Division.last hh (hh'.eventually he)
  let R := fun z : A × ℝ => (z.1-a,z.2)
  have hr : AnalyticAt ℝ R (a,0) :=
    ((analytic_fst _).fun_sub analyticAt_const).prod (analytic_snd _)
  have hr₀ : R (a,0) = 0 := by simp [R,Prod.zero_eq_mk]
  refine ⟨u ∘ R,(show AnalyticAt ℝ u (R (a,0)) by rwa [hr₀]).comp hr,?_⟩
  have ht := hr.continuousAt.tendsto
  rw [hr₀] at ht
  filter_upwards [ht.eventually he'] with z hz
  simpa [Function.comp_def,F,R] using hz

def dy (f : A × ℝ → ℝ) (z : A × ℝ) := fderiv ℝ f z (0,1)

lemma analytic_dy {f : A × ℝ → ℝ} {z : A × ℝ} (h : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (dy f) z := analytic_eval h.fderiv analyticAt_const

lemma dy_spec {f : A × ℝ → ℝ} {x : A} {y : ℝ} (h : AnalyticAt ℝ f (x,y)) :
    HasDerivAt (fun t => f (x,t)) (dy f (x,y)) y := by
  have hd : HasDerivAt (fun t => (x,t)) (0,1) y :=
    ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)).hasDerivAt
  exact h.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hd

/-- Nearby zeros in the last variable are given by a single analytic
graph whenever the derivative in that variable is nonzero. -/
theorem simple [CompleteSpace A] {f : A × ℝ → ℝ} {y : ℝ} (hf : AnalyticAt ℝ f (a,y))
    (hz : f (a,y) = 0) (hd : dy f (a,y) ≠ 0) :
    ∃ g : A → ℝ, AnalyticAt ℝ g a ∧ g a = y ∧
      ∀ᶠ z in 𝓝 (a,y), f z = 0 → g z.1 = z.2 := by
  let c := dy f (a,y)
  let u := fun z => c⁻¹ * f z
  have hu : AnalyticAt ℝ u (a,y) := analyticAt_const.fun_mul hf
  let L := c⁻¹ • fderiv ℝ f (a,y)
  have he (v : ℝ) : L (0,v) = v := by
    have h : ((0:A),v) = v • ((0:A),(1:ℝ)) := by simp
    rw [h,map_smul]
    change v * (c⁻¹ * c) = v
    rw [inv_mul_cancel₀ hd,mul_one]
  let F := fun z : A × ℝ => (z.1,u z)
  have hF : AnalyticAt ℝ F (a,y) := (analytic_fst _).prod hu
  have hD : HasFDerivAt F (triangular L he).toContinuousLinearMap (a,y) :=
    hasFDerivAt_fst.prodMk (hf.differentiableAt.hasFDerivAt.const_mul _)
  obtain ⟨g,hg,hg₀,_,hi⟩ := analytic_inverse hF hD
  have hF₀ : F (a,y) = (a,0) := by simp [F,u,hz]
  rw [hF₀] at hg hg₀
  refine ⟨fun p => (g (p,0)).2,(analytic_snd _).comp (hg.comp (f := fun p => (p,0))
    (x := a) (analyticAt_id.prod analyticAt_const)),congrArg Prod.snd hg₀,?_⟩
  filter_upwards [hi] with z he hz
  have he' : F z = (z.1,0) := by simp [F,u,hz]
  rw [← he',he]

end Param
end STLC3
