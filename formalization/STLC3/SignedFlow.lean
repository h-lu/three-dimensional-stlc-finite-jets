/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Evolution
public import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


/-- Continue an analytic identity known locally in an open region abutting
the base point. This is used for identities first obtained at positive times. -/
theorem analytic_identity {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {f g : E → H} {x : E} {U : Set E} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (hU : IsOpen U) (hx : x ∈ closure U)
    (he : ∀ᶠ y in 𝓝 x, y ∈ U → f y = g y) : f =ᶠ[𝓝 x] g := by
  obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff_ball.mp
    (hf.eventually_analyticAt.and (hg.eventually_analyticAt.and he))
  obtain ⟨z, hz, hzx⟩ := Metric.mem_closure_iff.mp hx r hr
  have hz' : z ∈ ball x r := by rw [mem_ball, dist_comm]; exact hzx
  have hfg : f =ᶠ[𝓝 z] g := by
    filter_upwards [hU.mem_nhds hz, isOpen_ball.mem_nhds hz'] with w hw hw'
    exact (hh w hw').2.2 hw
  have ha : AnalyticOnNhd ℝ f (ball x r) := fun w hw => (hh w hw).1
  have hb : AnalyticOnNhd ℝ g (ball x r) := fun w hw => (hh w hw).2.1
  have eq := ha.eqOn_of_preconnected_of_eventuallyEq hb (convex_ball _ _).isPreconnected hz' hfg
  filter_upwards [ball_mem_nhds x hr] with y hy
  exact eq hy

namespace System

variable {m : ℕ} (X : System m) {v : Input m} (hv : InCube v)

lemma evolve_comp_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {s : E → ℝ} {a : E → State}
    (hs : AnalyticAt ℝ s x) (ha : AnalyticAt ℝ a x) (hs₀ : s x = 0) (ha₀ : a x = 0) :
    AnalyticAt ℝ (fun y => X.evolve hv (s y) (a y)) x := by
  have h : AnalyticAt ℝ (Function.uncurry (X.evolve hv)) (s x, a x) := by
    rw [hs₀, ha₀]; exact X.evolve_analytic hv
  exact h.comp (f := fun y => (s y, a y)) (hs.prod ha)

lemma evolve_tendsto :
    Tendsto (Function.uncurry (X.evolve hv)) (𝓝 0) (𝓝 0) := by
  have ht := (X.evolve_analytic hv).continuousAt.tendsto
  rwa [show Function.uncurry (X.evolve hv) 0 = 0 from X.evolve_zero hv] at ht

abbrev Times := ℝ × ℝ × State

lemma evolve_pos_add :
    ∀ᶠ p in 𝓝 (0 : Times), 0 < p.1 → 0 < p.2.1 →
      X.evolve hv (p.1+p.2.1) p.2.2 = X.evolve hv p.2.1 (X.evolve hv p.1 p.2.2) := by
  let B := X.region
  obtain ⟨d, hd, he⟩ := X.evolve_actual
  obtain ⟨δ, hδ, hpath⟩ := X.evolve_path B
  have h₁ : ∀ᶠ p in 𝓝 (0 : Times), p.1 + p.2.1 ≤ δ :=
    (show ContinuousAt (fun p : Times => p.1+p.2.1) 0 by fun_prop).tendsto.eventually_le_const
      (by simpa using hδ)
  have h₂ : ∀ᶠ p in 𝓝 (0 : Times), ‖p.2.2‖ ≤ δ :=
    (show ContinuousAt (fun p : Times => ‖p.2.2‖) 0 by fun_prop).tendsto.eventually_le_const
      (by simpa using hδ)
  have h₃ : ∀ᶠ p in 𝓝 (0 : Times), p.2.1 ≤ d :=
    (show ContinuousAt (fun p : Times => p.2.1) 0 by fun_prop).tendsto.eventually_le_const hd
  have h₄ : ∀ᶠ p in 𝓝 (0 : Times), ‖X.evolve hv p.1 p.2.2‖ ≤ d := by
    have ht : Tendsto (fun p : Times => (p.1,p.2.2)) (𝓝 0) (𝓝 0) :=
      (show ContinuousAt (fun p : Times => (p.1,p.2.2)) 0 by fun_prop).tendsto
    exact ((X.evolve_tendsto hv).comp ht).norm.eventually_le_const (by simpa using hd)
  filter_upwards [h₁, h₂, h₃, h₄] with p hδp ha ht hx
  intro hs ht'
  obtain ⟨q, hq, hqb, hf⟩ := hpath hv ha
  rw [hf _ ⟨(add_pos hs ht').le, hδp⟩, hf _ ⟨hs.le, by linarith⟩]
  rw [hf _ ⟨hs.le, by linarith⟩] at hx
  have hi := hq.segment B ((Signal.constant v hv).admissible _) hqb hs.le ht'.le hδp
    (v := fun _ => v) (fun _ _ => rfl)
  rw [he hv ht'.le ht hx hi, add_comm]

/-- Local one-parameter group identity on a full neighborhood of the origin. -/
theorem evolve_add :
    ∀ᶠ p in 𝓝 (0 : Times),
      X.evolve hv (p.1+p.2.1) p.2.2 = X.evolve hv p.2.1 (X.evolve hv p.1 p.2.2) := by
  let U := {p : Times | 0 < p.1 ∧ 0 < p.2.1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const continuous_snd.fst)
  have hcl : (0 : Times) ∈ closure U := by
    have ht : Tendsto (fun t : ℝ => (t,t,(0 : State))) (𝓝[>] 0) (𝓝 (0 : Times)) :=
      (show ContinuousAt (fun t : ℝ => (t,t,(0 : State))) 0 by fun_prop).tendsto.mono_left
        nhdsWithin_le_nhds
    apply mem_closure_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact ⟨ht', ht'⟩
  have h₁ := analytic_fst (0 : Times)
  have h₂ : AnalyticAt ℝ (fun p : Times => p.2.1) 0 := (analytic_fst _).comp (analytic_snd _)
  have ha : AnalyticAt ℝ (fun p : Times => p.2.2) 0 := (analytic_snd _).comp (analytic_snd _)
  exact analytic_identity
    (X.evolve_comp_analytic hv (h₁.add h₂) ha (by simp) rfl)
    (X.evolve_comp_analytic hv h₂ (X.evolve_comp_analytic hv h₁ ha rfl rfl) rfl (X.evolve_zero hv))
    hU hcl ((X.evolve_pos_add hv).mono (fun p hp h => hp h.1 h.2))


theorem evolve_inverse :
    ∀ᶠ p in 𝓝 (0 : ℝ × State), X.evolve hv (-p.1) (X.evolve hv p.1 p.2) = p.2 := by
  have ht : Tendsto (fun p : ℝ × State => (p.1, -p.1, p.2)) (𝓝 0) (𝓝 0) := by
    change Tendsto _ _ (𝓝 ((0,0,0) : Times))
    simpa using (show ContinuousAt (fun p : ℝ × State => (p.1, -p.1, p.2)) 0 by fun_prop).tendsto
  filter_upwards [ht.eventually (X.evolve_add hv),
    (continuousAt_snd (p := (0 : ℝ × State))).tendsto.eventually X.evolve_zero_time] with p hh ha
  change X.evolve hv (p.1 + -p.1) p.2 = _ at hh
  rw [add_neg_cancel, ha hv] at hh
  exact hh.symm

lemma velocity_analytic (v : Input m) : AnalyticAt ℝ (X.velocity v) 0 :=
  X.drift_analytic.add (Finset.analyticAt_fun_sum
    (f := fun j x => v j • X.input j x) _
    (fun j _ => (analyticAt_const (v := v j)).smul (X.input_analytic j)))

lemma evolve_deriv_zero :
    ∀ᶠ a in 𝓝 (0 : State), HasDerivAt (fun t => X.evolve hv t a) (X.velocity v a) 0 := by
  obtain ⟨δ, hδ, hpath⟩ := X.evolve_path X.region
  have ht : Tendsto (fun a : State => ((0:ℝ),a)) (𝓝 0) (𝓝 0) :=
    (show ContinuousAt (fun a : State => ((0:ℝ),a)) 0 by fun_prop).tendsto
  filter_upwards [closedBall_mem_nhds (0 : State) hδ,
    ht.eventually (X.evolve_analytic hv).eventually_analyticAt,
    (X.velocity_analytic v).eventually_analyticAt] with a ha han hv'
  obtain ⟨q, hq, _, he⟩ := hpath hv (a := a) (by simpa using ha)
  let f := fun t => X.evolve hv t a
  have hf : AnalyticAt ℝ f 0 :=
    han.comp (f := fun t : ℝ => (t,a)) (analyticAt_id.prod analyticAt_const)
  have hf₀ : f 0 = a := (he _ (left_mem_Icc.mpr hδ.le)).trans hq.initial
  have hg : AnalyticAt ℝ (X.velocity v ∘ f) 0 :=
    (show AnalyticAt ℝ (X.velocity v) (f 0) by rwa [hf₀]).comp hf
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.mp
    (hf.deriv.eventually_analyticAt.and hg.eventually_analyticAt)
  let d := min δ (r/2)
  have hd : 0 < d := lt_min hδ (half_pos hr)
  have hdδ : d ≤ δ := min_le_left _ _
  have hh (s : ℝ) (hs : s ∈ Icc 0 d) : s ∈ ball (0 : ℝ) r := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr))
  have hdq := hq.restrict (show d ∈ Icc 0 δ from ⟨hd.le, hdδ⟩)
  have hfg : deriv f =ᵐ[volume.restrict (Icc 0 d)] X.velocity v ∘ f := by
    filter_upwards [hdq.equation, ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (ae_skip 0),
      ae_restrict_of_ae (ae_skip d)] with t ht htd h₀ h₁
    have ht' : t ∈ Ioo 0 d := ⟨lt_of_le_of_ne htd.1 (Ne.symm h₀), lt_of_le_of_ne htd.2 h₁⟩
    have hfe : f =ᶠ[𝓝 t] q := by
      filter_upwards [isOpen_Ioo.mem_nhds ht'] with s hs
      exact he _ ⟨hs.1.le, hs.2.le.trans hdδ⟩
    exact hfe.deriv_eq.trans (ht.deriv.trans (congrArg _ hfe.eq_of_nhds.symm))
  have hEq := Measure.eqOn_Icc_of_ae_eq volume hd.ne hfg
    (fun s hs => (hr' s (hh s hs)).1.continuousAt.continuousWithinAt)
    (fun s hs => (hr' s (hh s hs)).2.continuousAt.continuousWithinAt)
  have hd₀ := hEq (left_mem_Icc.mpr hd.le)
  rw [Function.comp_apply, hf₀] at hd₀
  exact hd₀ ▸ hf.differentiableAt.hasDerivAt

/-- Differential equation also for the signed analytic extension. -/
theorem evolve_deriv :
    ∀ᶠ p in 𝓝 (0 : ℝ × State),
      HasDerivAt (fun t => X.evolve hv t p.2) (X.velocity v (X.evolve hv p.1 p.2)) p.1 := by
  have ht : Tendsto (fun p : ℝ × State => (p.1, (0:ℝ), p.2)) (𝓝 0) (𝓝 0) :=
    (show ContinuousAt (fun p : ℝ × State => (p.1, (0:ℝ), p.2)) 0 by fun_prop).tendsto
  filter_upwards [ht.eventually (X.evolve_add hv).eventually_nhds,
    (X.evolve_tendsto hv).eventually (X.evolve_deriv_zero hv)] with p hp hd
  have htm : Tendsto (fun s : ℝ => (p.1, s-p.1, p.2)) (𝓝 p.1) (𝓝 (p.1, 0, p.2)) := by
    simpa using (show ContinuousAt (fun s : ℝ => (p.1, s-p.1, p.2)) p.1 by fun_prop).tendsto
  have hi := (show HasDerivAt (fun t => X.evolve hv t (X.evolve hv p.1 p.2))
    (X.velocity v (X.evolve hv p.1 p.2)) (p.1-p.1) by rwa [sub_self]).scomp p.1 (h := fun t => t-p.1)
      ((hasDerivAt_id' p.1).sub_const p.1)
  rw [one_smul] at hi
  apply hi.congr_of_eventuallyEq
  filter_upwards [htm.eventually hp] with s hs
  simpa [Function.comp_apply] using hs

end System
end STLC3
