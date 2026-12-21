/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Average

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Average
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E}

def primitive (g : ℝ → E) (r : ℝ) := ∫ t in (0:ℝ)..r, g t

omit [CompleteSpace E] in
@[simp] lemma primitive_zero (g : ℝ → E) : primitive g 0 = 0 := by simp [primitive]

theorem primitive_analytic (hg : AnalyticAt ℝ g 0) : AnalyticAt ℝ (primitive g) 0 := by
  obtain ⟨V,hV,he⟩ := Superposition.analytic UnitTime hg
  let L := (segment (E := ℝ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
  have ha : AnalyticAt ℝ (fun r => integral (V (L r))) 0 :=
    ((integral (E := E)).analyticAt _).comp
      (hV.comp_of_eq (L.analyticAt _) (map_zero L))
  refine (analyticAt_id.fun_smul ha).congr ?_
  have ht := L.continuous.tendsto 0
  rw [map_zero] at ht
  filter_upwards [ht.eventually he] with r hr
  have hh : integral (V (L r)) = ∫ t in (0:ℝ)..1, g (t*r) := by
    rw [integral_eval]
    apply intervalIntegral.integral_congr
    intro t ht'
    rw [uIcc_of_le zero_le_one] at ht'
    rw [extPath,projIcc_of_mem _ ht',hr]
    change g ((0:ℝ) + t • (r-0)) = _
    simp
  simp only [id_eq,hh,intervalIntegral.smul_integral_comp_mul_right,zero_mul,one_mul,primitive]

theorem primitive_deriv (hg : AnalyticAt ℝ g 0) :
    ∀ᶠ r in 𝓝 (0:ℝ), HasDerivAt (primitive g) (g r) r := by
  obtain ⟨δ,hδ,ha⟩ := Metric.eventually_nhds_iff_ball.mp hg.eventually_analyticAt
  have hc : ContinuousOn g (ball 0 δ) := fun x hx => (ha x hx).continuousAt.continuousWithinAt
  filter_upwards [ball_mem_nhds (0:ℝ) hδ] with r hr
  have hs := (convex_ball (0:ℝ) δ).ordConnected.uIcc_subset (mem_ball_self hδ) hr
  exact intervalIntegral.integral_hasDerivAt_right (hc.mono hs).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_ball r hr) (ha r hr).continuousAt

end Average
end STLC3
