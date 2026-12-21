/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GermNormalize
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace AnalyticGerm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

lemma comp_iterated {F : E → G} {L : H →L[ℝ] E} {x : H}
    (h : AnalyticAt ℝ F (L x)) (n : ℕ) :
    iteratedFDeriv ℝ n (F ∘ L) x =
      (iteratedFDeriv ℝ n F (L x)).compContinuousLinearMap (fun _ => L) := by
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff_ball.mp h.eventually_analyticAt
  let U := ball (L x) r
  have hu : IsOpen U := isOpen_ball
  have hv := hu.preimage L.continuous
  have hx : L x ∈ U := mem_ball_self hr
  have ha : AnalyticOnNhd ℝ F U := he
  have hh := L.iteratedFDerivWithin_comp_right
    (ha.contDiffOn (n := n) hu.uniqueDiffOn) hu.uniqueDiffOn hv.uniqueDiffOn hx (le_refl _)
  rwa [iteratedFDerivWithin_of_isOpen _ hv (show x ∈ L ⁻¹' U from hx),
    iteratedFDerivWithin_of_isOpen _ hu hx] at hh

lemma slice_iterated {f : E × H → G} {p : E} {q : H}
    (hf : AnalyticAt ℝ f (p,q)) (n : ℕ) :
    iteratedFDeriv ℝ n (fun y => f (p,y)) q =
      (iteratedFDeriv ℝ n f (p,q)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ E H) := by
  let L := ContinuousLinearMap.inr ℝ E H
  let F := fun z : E × H => f ((p,0)+z)
  have he : (p,(0:H)) + L q = (p,q) := by simp [L]
  have ha : AnalyticAt ℝ F (L q) :=
    hf.comp_of_eq (analyticAt_const.fun_add analyticAt_id) he
  have h := comp_iterated (L := L) ha n
  have ht : F ∘ L = fun y => f (p,y) := by ext; simp [L,F]
  rw [ht] at h
  unfold F at h
  rw [iteratedFDeriv_comp_add_left,he] at h
  exact h

lemma slice_le {f : E × H → G} {p : E} {q : H} (hf : AnalyticAt ℝ f (p,q)) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f (p,y)) q‖ ≤ ‖iteratedFDeriv ℝ n f (p,q)‖ := by
  rw [slice_iterated hf]
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro v
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simpa [Prod.norm_def] using (iteratedFDeriv ℝ n f (p,q)).le_opNorm
    (fun i => (0,v i))

end AnalyticGerm
end STLC3
