/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Weierstrass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Companion

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E × ℝ → ℝ}

/-- Introduce a dummy coefficient on the dividend so the normalized
companion construction applies. Evaluate at two nearby constant values
of that coefficient and subtract. -/
theorem free_remainder (n : ℕ) (hf : AnalyticAt ℝ f 0) :
    ∃ (r : ℝ) (U : E × Coeff (n+1) × ℝ → ℝ) (R : E × Coeff (n+1) → Coeff (n+1)),
      0 < r ∧ AnalyticAt ℝ U 0 ∧ AnalyticAt ℝ R 0 ∧
      ∀ᶠ z in 𝓝 (0:E × Coeff (n+1) × ℝ),
        f (z.1,r*z.2.2) = U z * poly z.2.1 z.2.2 + ev z.2.2 (R (z.1,z.2.1)) := by
  let g := fun z : (ℝ × E) × ℝ => z.2^(n+1) + z.1.1*f (z.1.2,z.2)
  have hg : AnalyticAt ℝ g 0 :=
    ((analytic_snd _).fun_pow _).fun_add
      (((analytic_fst _).comp (analytic_fst _)).fun_mul
        (hf.comp_of_eq (((analytic_snd _).comp (analytic_fst _)).prod (analytic_snd _)) rfl))
  obtain ⟨r,U,R,hr,hU,hR,_,_,he⟩ := remainder (n := n) hg
    (Eventually.of_forall (fun t => by simp [g]))
  let j := fun (a : ℝ) (z : E × Coeff (n+1) × ℝ) => ((a,z.1),z.2)
  let k := fun (a : ℝ) (z : E × Coeff (n+1)) => ((a,z.1),z.2)
  have hj (a) : AnalyticAt ℝ (j a) 0 :=
    (analyticAt_const.prod (analytic_fst _)).prod (analytic_snd _)
  have hk (a) : AnalyticAt ℝ (k a) 0 :=
    (analyticAt_const.prod (analytic_fst _)).prod (analytic_snd _)
  have hj' : Tendsto (fun a => j a 0) (𝓝 0) (𝓝 0) := by
    exact (show Continuous (fun a => j a 0) by unfold j; fun_prop).tendsto _
  have hk' : Tendsto (fun a => k a 0) (𝓝 0) (𝓝 0) := by
    exact (show Continuous (fun a => k a 0) by unfold k; fun_prop).tendsto _
  have hs := (hj'.eventually (hU.eventually_analyticAt.and (eventually_eventually_nhds.mpr he))).and
    (hk'.eventually hR.eventually_analyticAt)
  obtain ⟨a,⟨⟨hu,ha⟩,hv⟩,ha'⟩ := ((hs.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).and
    eventually_mem_nhdsWithin).exists
  change 0 < a at ha'
  let A := fun z => (U (j a z)-U (j 0 z))/a
  let B := fun z => a⁻¹ • (R (k a z)-R (k 0 z))
  have hu' : AnalyticAt ℝ U (j 0 0) := hU
  have hv' : AnalyticAt ℝ R (k 0 0) := hR
  refine ⟨r,A,B,hr,((hu.comp (hj a)).fun_sub (hu'.comp (hj 0))).fun_div analyticAt_const ha'.ne',
    analyticAt_const.fun_smul ((hv.comp (hk a)).fun_sub (hv'.comp (hk 0))),?_⟩
  filter_upwards [(hj a).continuousAt.tendsto.eventually ha,
    (hj 0).continuousAt.tendsto.eventually he] with z hz h₀
  dsimp only [j,g] at hz h₀
  unfold A B j k
  rw [map_smul, map_sub, smul_eq_mul]
  field_simp
  linarith


/-- Real analytic Weierstrass division by a monic polynomial whose
lower coefficients vanish at the parameter origin. -/
theorem divide_monic {c : E → Coeff n} (hf : AnalyticAt ℝ f 0)
    (hc : AnalyticAt ℝ c 0) (hc₀ : c 0 = 0) :
    ∃ (Q : E × ℝ → ℝ) (B : E → Coeff n), AnalyticAt ℝ Q 0 ∧ AnalyticAt ℝ B 0 ∧
      ∀ᶠ z in 𝓝 (0:E × ℝ), f z = Q z * poly (c z.1) z.2 + ev z.2 (B z.1) := by
  cases n with
  | zero =>
    refine ⟨f,fun _ => 0,hf,analyticAt_const,Eventually.of_forall ?_⟩
    intro z
    simp [poly,ev_apply]
  | succ n =>
    obtain ⟨r,U,R,hr,hU,hR,he⟩ := free_remainder n hf
    let w := rescale (n+1) r⁻¹ ∘ c
    have hw : AnalyticAt ℝ w 0 := ((rescale _ _).analyticAt _).comp hc
    have hw₀ : w 0 = 0 := by simp [w,hc₀]
    let j := fun z : E × ℝ => (z.1,w z.1,z.2/r)
    let k := fun x : E => (x,w x)
    have hj : AnalyticAt ℝ j 0 :=
      (analytic_fst _).prod ((hw.comp (x := (0:E × ℝ)) (f := Prod.fst) (analytic_fst _)).prod
        ((analytic_snd _).fun_div analyticAt_const hr.ne'))
    have hk : AnalyticAt ℝ k 0 := analyticAt_id.prod hw
    have hj₀ : j 0 = 0 := by simp [j,hw₀]
    have hk₀ : k 0 = 0 := by simp [k,hw₀]
    let B := fun x (i : Fin (n+1)) => R (k x) i / r^i.val
    have hB : AnalyticAt ℝ B 0 := by
      apply AnalyticAt.pi (f := fun i x => R (k x) i / r^i.val)
      intro i
      exact (((ContinuousLinearMap.proj i : Coeff (n+1) →L[ℝ] ℝ).analyticAt _).comp
        (hR.comp_of_eq hk hk₀)).fun_div analyticAt_const (pow_ne_zero _ hr.ne')
    refine ⟨fun z => U (j z)*r⁻¹^(n+1),B,(hU.comp_of_eq hj hj₀).fun_mul analyticAt_const,hB,?_⟩
    have ht := hj.continuousAt.tendsto
    rw [hj₀] at ht
    filter_upwards [ht.eventually he] with z hz
    change f (z.1,r*(z.2/r)) = U (j z) * poly (rescale _ r⁻¹ (c z.1)) (z.2/r) +
      ev (z.2/r) (R (k z.1)) at hz
    rw [mul_div_cancel₀ _ hr.ne',Prod.mk.eta,poly_rescale (inv_ne_zero hr.ne'),
      div_inv_eq_mul,div_mul_cancel₀ _ hr.ne',← mul_assoc] at hz
    rw [hz,ev_apply,ev_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [div_pow]
    unfold B
    ring

variable [CompleteSpace E]

theorem divide {g : E × ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    (h : ¬∀ᶠ t in 𝓝 (0:ℝ), g (0,t) = 0) :
    ∃ d : ℕ, ∀ (F : E × ℝ → ℝ), AnalyticAt ℝ F 0 →
      ∃ (Q : E × ℝ → ℝ) (B : E → Coeff d), AnalyticAt ℝ Q 0 ∧ AnalyticAt ℝ B 0 ∧
        ∀ᶠ z in 𝓝 (0:E × ℝ), F z = Q z * g z + ev z.2 (B z.1) := by
  obtain ⟨d,c,U,hc,hc₀,hU,hU₀,he⟩ := weierstrass hg h
  refine ⟨d,?_⟩
  intro F hF
  obtain ⟨Q,B,hQ,hB,hf'⟩ := divide_monic hF hc hc₀
  refine ⟨fun z => Q z / U z,B,hQ.fun_div hU hU₀,hB,?_⟩
  filter_upwards [he,hf',hU.continuousAt.eventually_ne hU₀] with z hz hz' hu
  rw [hz',hz,← mul_assoc,div_mul_cancel₀ _ hu]

end Companion
end STLC3
