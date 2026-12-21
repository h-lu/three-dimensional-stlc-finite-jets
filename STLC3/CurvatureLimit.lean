/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WordNormalized
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace SecondOrder
open Tame.Preparation

lemma line_nonnegative {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hm : IsLocalMin f 0) :
    0 ≤ deriv (deriv f) 0 := by
  obtain ⟨c,hc,he⟩ := leading hf (by
    simpa only [hm.deriv_eq_zero] using hf.differentiableAt.hasDerivAt)
  rw [he,smul_eq_mul]
  apply mul_nonneg (by norm_num)
  apply ge_of_tendsto hc.scaled
  filter_upwards [(show ∀ᶠ t in 𝓝 (0:ℝ), f 0 ≤ f t from hm).filter_mono nhdsWithin_le_nhds]
    with t ht
  simp only [smul_eq_mul]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr ht)

lemma slice_hessian {f : ℝ × ℝ → ℝ} {s : ℝ} (hf : AnalyticAt ℝ f (s,0)) :
    deriv (deriv (fun t => f (s,t))) 0 = hessian f (s,0) (0,1) (0,1) := by
  simpa using! along_affine hf (0,1) 0 0

lemma limit_nonnegative {f : ℝ × ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hm : ∀ᶠ s in tiny, IsLocalMin (fun t => f (s,t)) 0) :
    0 ≤ deriv (deriv (fun t => f (0,t))) 0 := by
  let v : ℝ × ℝ := (0,1)
  have ht : Tendsto (fun s : ℝ => (s,(0:ℝ))) tiny (𝓝 0) :=
    tiny_limit.prodMk_nhds tendsto_const_nhds
  have hh : ContinuousAt (fun p => hessian f p v v) 0 :=
    (hf.fderiv.fderiv.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
  rw [slice_hessian hf]
  apply ge_of_tendsto (hh.tendsto.comp ht)
  filter_upwards [hm,ht.eventually hf.eventually_analyticAt] with s hs ha
  change 0 ≤ hessian f (s,0) (0,1) (0,1)
  rw [← slice_hessian ha]
  exact line_nonnegative (ha.comp (analyticAt_const.prod analyticAt_id)) hs

end SecondOrder

end STLC3
