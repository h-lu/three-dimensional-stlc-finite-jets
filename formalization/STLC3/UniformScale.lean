/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Retiming
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


section
variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

lemma analytic_linear_factor {f : E → G} (hf : AnalyticAt ℝ f 0) (h₀ : f 0 = 0) :
    ∃ J : E → E →L[ℝ] G, AnalyticAt ℝ J 0 ∧ J 0 = fderiv ℝ f 0 ∧
      ∀ᶠ p in 𝓝 0, f p = J p p := by
  obtain ⟨D, hd, hd₀, he⟩ := Average.factor hf
  have ha : AnalyticAt ℝ (fun p : E => (p,(0:E))) 0 := analyticAt_id.prod analyticAt_const
  refine ⟨fun p => D (p,0), hd.comp (f := fun p => (p,0)) ha, hd₀, ?_⟩
  filter_upwards [ha.continuousAt.tendsto.eventually he] with p hp
  simpa [h₀] using hp

/-- Uniform analytic division along bounded rays. The radius works simultaneously
for all directions, including those in a noncompact ball of operators. -/
theorem uniform_scaled_composition {f : E → G} {g : ℝ × G → H}
    (hf : AnalyticAt ℝ f 0) (h₀ : f 0 = 0) (hg : AnalyticAt ℝ g 0)
    (k : ℕ) (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : E, ‖x‖ ≤ M → ∃ a : ℝ → G, a 0 = 0 ∧
      AnalyticOnNhd ℝ a (ball 0 δ) ∧
      (∀ s ∈ ball (0 : ℝ) δ, f (s^(k+1) • x) = s^k • a s) ∧
      AnalyticOnNhd ℝ (fun s => g (s,a s)) (ball 0 δ) := by
  obtain ⟨J, hJ, _, he⟩ := analytic_linear_factor hf h₀
  let C := ‖J 0‖ + 1
  have hb := hJ.continuousAt.norm.tendsto.eventually_le_const (show ‖J 0‖ < C by
    unfold C; linarith)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hJ.eventually_analyticAt.and (he.and hb))
  obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff_ball.mp hg.eventually_analyticAt
  have h₁ : ∀ᶠ t in 𝓝 (0 : ℝ), |t|^(k+1) * M < r :=
    (show ContinuousAt (fun t : ℝ => |t|^(k+1) * M) 0 by fun_prop).tendsto.eventually_lt_const
      (by simpa using hr)
  have h₂ : ∀ᶠ t in 𝓝 (0 : ℝ), |t| * (C*M) < d :=
    (show ContinuousAt (fun t : ℝ => |t| * (C*M)) 0 by fun_prop).tendsto.eventually_lt_const
      (by simpa using hd)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.mp
    (h₁.and (h₂.and (show ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ ball 0 d from ball_mem_nhds _ hd)))
  refine ⟨δ, hδ, ?_⟩
  intro x hx
  let z := fun t : ℝ => t^(k+1) • x
  let a := fun t : ℝ => t • J (z t) x
  have hz (t) (ht : t ∈ ball (0 : ℝ) δ) : z t ∈ ball (0 : E) r := by
    unfold z
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_pow]
    exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans_lt (hδ' t ht).1
  have ha : AnalyticOnNhd ℝ a (ball 0 δ) := by
    intro t ht
    have hza : AnalyticAt ℝ z t := (analyticAt_id.fun_pow _).fun_smul analyticAt_const
    have hx' : AnalyticAt ℝ (fun _ : ℝ => x) t := analyticAt_const
    exact analyticAt_id.fun_smul (analytic_eval ((hball _ (hz t ht)).1.comp hza) hx')
  refine ⟨a, by simp [a], ha, ?_, ?_⟩
  · intro t ht
    change f (z t) = _
    rw [(hball _ (hz t ht)).2.1]
    unfold a
    rw [smul_smul, ← pow_succ]
    exact map_smul _ _ _
  · intro t ht
    have hJx := (hball _ (hz t ht)).2.2
    have hxt : ‖J (z t) x‖ ≤ C*M := (J (z t) |>.le_opNorm _).trans
      (mul_le_mul hJx hx (norm_nonneg _) (by unfold C; positivity))
    have hat : ‖a t‖ < d := by
      unfold a
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hxt (abs_nonneg _)).trans_lt (hδ' t ht).2.1
    have hdt : ‖t‖ < d := by simpa using (hδ' t ht).2.2
    exact (hd' _ (System.Response.pair_mem_ball hdt hat)).comp
      (f := fun t => (t,a t)) (analyticAt_id.prod (ha t ht))

end


namespace System
variable {m k : ℕ} {X : System m} {H : Type*} [NormedAddCommGroup H]
  [NormedSpace ℝ H] [CompleteSpace H] {g : ℝ × State → H}

/-- One analytic interval for testing all normalized signals. -/
theorem scaled_endpoints (X : System m) (hg : AnalyticAt ℝ g 0) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : Signal m, ∃ a : ℝ → State, a 0 = 0 ∧
      AnalyticOnNhd ℝ a (ball 0 δ) ∧
      (∀ s ∈ ball (0 : ℝ) δ, X.endpoint w (s^(k+1)) 0 = s^k • a s) ∧
      AnalyticOnNhd ℝ (fun s => g (s,a s)) (ball 0 δ) := by
  let f := fun x : Param m => X.response.value x finish
  have hf : AnalyticAt ℝ f 0 :=
    ((ContinuousMap.evalCLM ℝ (M := State) finish).analyticAt _).comp X.response.analytic
  have hf₀ : f 0 = 0 := by simp [f, X.response.zero]
  obtain ⟨δ, hδ, he⟩ := uniform_scaled_composition hf hf₀ hg k (m+1:ℝ)
  refine ⟨δ, hδ, ?_⟩
  intro w
  have hw : ‖(w.driver, (0:State))‖ ≤ (m+1:ℝ) := by
    rw [Prod.norm_def, norm_zero]
    exact max_le w.driver_norm (by positivity)
  obtain ⟨a, ha, ha', he', hg'⟩ := he (w.driver,0) hw
  refine ⟨a, ha, ha', ?_, hg'⟩
  intro s hs
  have hh := he' s hs
  rw [Prod.smul_mk, smul_zero] at hh
  exact hh

end System

end STLC3
