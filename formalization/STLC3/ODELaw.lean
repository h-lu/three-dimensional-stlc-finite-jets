/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ODEEndpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace LocalODE
open Average
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {T : ℝ} {x : E} {q : C(UnitTime,E)}

variable (D : Solver F)

namespace Solver
variable [CompleteSpace E]

lemma integral (hF : AnalyticAt ℝ F 0) :
    ∀ᶠ p in 𝓝 (0 : ℝ × E),
      HasDerivAt (fun t => ∫ r in (0:ℝ)..t, F (D.endAt (r,p.2)))
        (F (D.endAt p)) p.1 ∧
      IntervalIntegrable (fun t => F (D.endAt (t,p.2))) volume 0 p.1 := by
  obtain ⟨δ,hδ,ha⟩ := Metric.eventually_nhds_iff_ball.mp
    (D.analytic.eventually_analyticAt.and (D.analytic.continuousAt.tendsto.eventually
      (show ∀ᶠ x in 𝓝 (D.endAt 0), ContinuousAt F x by
        rw [D.zero]
        exact hF.eventually_analyticAt.mono fun _ h => h.continuousAt)))
  filter_upwards [ball_mem_nhds (0:ℝ × E) hδ] with p hp
  rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hp
  have hc : ∀ t ∈ ball (0:ℝ) δ, ContinuousAt (fun t => F (D.endAt (t,p.2))) t := by
    intro t ht
    have h := ha (t,p.2) (by
      rw [mem_ball,dist_zero_right,Prod.norm_def]
      exact max_lt (by simpa using ht) hp.2)
    exact (h.2.comp h.1.continuousAt).tendsto.comp (f := fun s => (s,p.2))
      (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have hm : p.1 ∈ ball (0:ℝ) δ := by simpa using hp.1
  have hs := (convex_ball (0:ℝ) δ).ordConnected.uIcc_subset (mem_ball_self hδ) hm
  have hh : ContinuousOn (fun t => F (D.endAt (t,p.2))) (ball 0 δ) :=
    fun _ h => (hc _ h).continuousWithinAt
  have hi := (hh.mono hs).intervalIntegrable (μ := volume)
  exact ⟨intervalIntegral.integral_hasDerivAt_right hi
    (hh.stronglyMeasurableAtFilter isOpen_ball _ hm) (hc _ hm),hi⟩

theorem deriv (hF : AnalyticAt ℝ F 0) : ∀ᶠ p in 𝓝 (0 : ℝ × E),
    HasDerivAt (fun t => D.endAt (t,p.2)) (F (D.endAt p)) p.1 := by
  filter_upwards [D.equation.eventually_nhds,D.integral hF] with p he h
  have ht : Tendsto (fun t => (t,p.2)) (𝓝 p.1) (𝓝 p) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact (h.1.const_add p.2).congr_of_eventuallyEq (ht.eventually he)

lemma projection {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] (hF : AnalyticAt ℝ F 0) (L : E →L[ℝ] P) (v : P)
    (hv : ∀ x, L (F x) = v) :
    ∀ᶠ p in 𝓝 (0 : ℝ × E), L (D.endAt p) = L p.2 + p.1 • v := by
  filter_upwards [D.equation,D.integral hF] with p he h
  calc
    _ = L p.2 + L (∫ t in (0:ℝ)..p.1, F (D.endAt (t,p.2))) := by rw [he,map_add]
    _ = _ := by
      rw [← L.intervalIntegral_comp_comm h.2]
      simp [hv]

end Solver
end LocalODE
end STLC3
