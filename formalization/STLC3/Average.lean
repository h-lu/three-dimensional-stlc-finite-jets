/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.IntegralDriver
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Average
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def extPath (q : C(UnitTime,E)) (t : ℝ) := q (projIcc 0 1 zero_le_one t)

omit [NormedSpace ℝ E] in
lemma extPath_cont (q : C(UnitTime,E)) : Continuous (extPath q) :=
  q.continuous.comp continuous_projIcc

omit [NormedSpace ℝ E] in
lemma extPath_int (q : C(UnitTime,E)) : IntervalIntegrable (extPath q) volume 0 1 :=
  (extPath_cont q).intervalIntegrable _ _

def integralLinear : C(UnitTime,E) →ₗ[ℝ] E where
  toFun q := ∫ s in (0:ℝ)..1, extPath q s
  map_add' p q := intervalIntegral.integral_add (extPath_int p) (extPath_int q)
  map_smul' c _ := intervalIntegral.integral_smul c _

def integral : C(UnitTime,E) →L[ℝ] E :=
  integralLinear.mkContinuous 1 (by
    intro q
    exact (intervalIntegral.norm_integral_le_of_norm_le_const
      (f := extPath q) (a := 0) (b := 1) (fun s _ => q.norm_coe_le_norm _)).trans (by simp))

lemma integral_eval (q : C(UnitTime,E)) : integral q = ∫ s in (0:ℝ)..1, extPath q s := rfl

lemma integral_const [CompleteSpace E] (q : C(UnitTime,E)) (x : E) (h : ∀ s, q s = x) :
    integral q = x := by
  rw [integral_eval]
  simp only [extPath, h, intervalIntegral.integral_const, sub_zero, one_smul]

def line (p : E × E) : C(UnitTime,E) :=
  ⟨fun s => p.2 + s.val • (p.1 - p.2), by fun_prop⟩

def lineLinear : E × E →ₗ[ℝ] C(UnitTime,E) where
  toFun := line
  map_add' p q := by
    ext s
    simp only [line, ContinuousMap.coe_mk, ContinuousMap.add_apply, Prod.fst_add, Prod.snd_add,
      add_sub_add_comm, smul_add]
    abel
  map_smul' c p := by
    ext s
    simp only [line, ContinuousMap.coe_mk, ContinuousMap.smul_apply, Prod.smul_fst, Prod.smul_snd,
      smul_add, smul_sub, smul_comm c, RingHom.id_apply]

def segment : E × E →L[ℝ] C(UnitTime,E) :=
  lineLinear.mkContinuous 3 (by
    intro p
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro s
    change ‖p.2 + s.val • (p.1 - p.2)‖ ≤ _
    have hs : ‖s.val • (p.1 - p.2)‖ ≤ ‖p.1 - p.2‖ := by
      rw [norm_smul, Real.norm_of_nonneg s.property.1]
      exact mul_le_of_le_one_left (norm_nonneg _) s.property.2
    exact (norm_add_le _ _).trans (by linarith [norm_fst_le p, norm_snd_le p, norm_sub_le p.1 p.2]))


variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

lemma factor_eq {f : E → G} (p : E × E) (A : C(UnitTime, E →L[ℝ] G))
    (h : ∀ s : UnitTime, HasFDerivAt f (A s) (segment p s)) :
    f p.1 - f p.2 = integral A (p.1 - p.2) := by
  let d := p.1 - p.2
  let g := fun t : ℝ => p.2 + t • d
  have hg (t : ℝ) : HasDerivAt g d t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add p.2
  have hder (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (f ∘ g) (extPath A t d) t := by
    rw [uIcc_of_le zero_le_one] at ht
    rw [extPath, projIcc_of_mem _ ht]
    exact (h ⟨t, ht⟩).comp_hasDerivAt t (hg t)
  have hint : IntervalIntegrable (fun t => extPath A t d) volume 0 1 :=
    ((ContinuousLinearMap.apply ℝ G d).continuous.comp (extPath_cont A)).intervalIntegrable _ _
  rw [integral_eval, ContinuousLinearMap.intervalIntegral_apply (extPath_int A)]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  simpa [Function.comp_apply, g, d] using he.symm

/-- Analytic divided differences in Banach spaces. The identity is local in
both endpoints and does not require inverting a displacement or a time. -/
theorem factor {f : E → G} (hf : AnalyticAt ℝ f 0) :
    ∃ D : E × E → E →L[ℝ] G, AnalyticAt ℝ D 0 ∧ D 0 = fderiv ℝ f 0 ∧
      ∀ᶠ p in 𝓝 (0 : E × E), f p.1 - f p.2 = D p (p.1 - p.2) := by
  obtain ⟨V, hv, he⟩ := Superposition.analytic UnitTime hf.fderiv
  let D := fun p : E × E => integral (V (segment p))
  have hz : (segment (E := E)) 0 = 0 := map_zero _
  have hc := (segment (E := E)).continuous.tendsto 0
  rw [hz] at hc
  refine ⟨D, ?_, ?_, ?_⟩
  · have hg : AnalyticAt ℝ V (segment (0 : E × E)) := by rwa [hz]
    exact ((integral (E := E →L[ℝ] G)).analyticAt _).comp (hg.comp ((segment (E := E)).analyticAt _))
  · unfold D
    rw [hz]
    exact integral_const _ _ (fun s => he.self_of_nhds s)
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  filter_upwards [hc.eventually he, hc.eventually (ball_mem_nhds _ hr)] with p hp hpr
  apply factor_eq p (V (segment p))
  intro s
  rw [hp s]
  have hs : segment p s ∈ ball (0 : E) r := by
    rw [dist_zero_right] at hpr
    rw [mem_ball, dist_zero_right]
    exact ((segment p).norm_coe_le_norm s).trans_lt hpr
  exact (hr' _ hs).differentiableAt.hasFDerivAt

end Average
end STLC3
