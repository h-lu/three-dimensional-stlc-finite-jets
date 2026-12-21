/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SampleSelection

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Param
open Sturm

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {b : B} {f : B × ℝ → ℝ}

/-- Maximal common power of one coordinate, including germs with
parameters in the other coordinates. -/
theorem time_factor (hf : AnalyticAt ℝ f (b,0))
    (hn : ¬∀ᶠ z in 𝓝 (b,(0:ℝ)), f z = 0) :
    ∃ (n : ℕ) (g : B × ℝ → ℝ), AnalyticAt ℝ g (b,0) ∧
      (¬∀ᶠ y in 𝓝 b, g (y,0) = 0) ∧ ∀ᶠ z in 𝓝 (b,(0:ℝ)), f z = z.2^n * g z := by
  by_contra! h
  have hall (n : ℕ) : ∃ g : B × ℝ → ℝ, AnalyticAt ℝ g (b,0) ∧
      ∀ᶠ z in 𝓝 (b,(0:ℝ)), f z = z.2^n * g z := by
    induction n with
    | zero => exact ⟨f,hf,Eventually.of_forall (fun _ => by simp)⟩
    | succ n ih =>
      obtain ⟨g,hg,he⟩ := ih
      have hz : ∀ᶠ y in 𝓝 b, g (y,0) = 0 := by
        by_contra hh
        obtain ⟨z,hz,hz'⟩ := ((h n g hg (fun H => hh (H.mono (fun _ hp => not_not.mp hp)))).and_eventually he).exists
        exact hz hz'
      obtain ⟨u,hu,he'⟩ := divide hg hz
      refine ⟨u,hu,?_⟩
      filter_upwards [he,he'] with z hz hz'
      rw [hz,hz',smul_eq_mul,pow_succ,mul_assoc]
  let R := fun z : B × ℝ => (b,(0:ℝ)) + z
  have hr : AnalyticAt ℝ R 0 := analyticAt_const.fun_add analyticAt_id
  have h₀ : R 0 = (b,0) := add_zero _
  obtain ⟨v,_,hv⟩ := regular_axis (ι := Unit) (f := fun _ => f ∘ R)
    (fun _ => hf.comp_of_eq hr h₀)
  rcases hv () with h|h
  · apply hn
    have ht : Tendsto (fun z => z-(b,(0:ℝ))) (𝓝 (b,0)) (𝓝 0) := by
      simpa using (show ContinuousAt (fun z => z-(b,(0:ℝ))) (b,0) by fun_prop).tendsto
    simpa [Function.comp_def,R] using ht.eventually h
  let L := fun t : ℝ => R (t • v)
  have hl : AnalyticAt ℝ L 0 :=
    hr.comp_of_eq (f := fun t : ℝ => t • v) (analyticAt_id.fun_smul analyticAt_const)
      (zero_smul _ _)
  have hl₀ : L 0 = (b,0) := by simp [L,h₀]
  obtain ⟨n,c,hc,he⟩ := Leading.exists_of_nonzero (hf.comp_of_eq hl hl₀) h
  obtain ⟨g,hg,hd⟩ := hall (n+1)
  have ht := hl.continuousAt.tendsto
  rw [hl₀] at ht
  have hh : Leading (n+1) (f ∘ L) (v.2^(n+1) * g (b,0)) := by
    refine ⟨fun t => v.2^(n+1) * g (L t),analyticAt_const.fun_mul (hg.comp_of_eq hl hl₀),
      by simp only [hl₀],?_⟩
    filter_upwards [ht.eventually hd] with t hh
    rw [Function.comp_apply,hh,show (L t).2 = t*v.2 by simp [L,R],mul_pow,
      smul_eq_mul,mul_assoc]
  exact hc (he.unique (hh.mono n.lt_succ_self))

/-- A nonzero analytic germ remains a nonzero germ nearby. -/
lemma nonzero_near {g : B → ℝ} (hg : AnalyticAt ℝ g b)
    (hn : ¬∀ᶠ p in 𝓝 b, g p = 0) :
    ∀ᶠ y in 𝓝 b, ¬∀ᶠ p in 𝓝 y, g p = 0 := by
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff_ball.mp hg.eventually_analyticAt
  have ha : AnalyticOnNhd ℝ g (ball b r) := he
  filter_upwards [ball_mem_nhds b hr] with y hy hz
  have hh := ha.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0)
    (fun _ _ => analyticAt_const) (convex_ball _ _).isPreconnected hy hz
  exact hn ((eventually_mem_set.mpr (ball_mem_nhds b hr)).mono (fun _ hp => hh hp))

end Param
end STLC3
