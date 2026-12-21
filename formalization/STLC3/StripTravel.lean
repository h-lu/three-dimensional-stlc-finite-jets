/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StripPowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Scale
open Tame.Preparation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : ℝ × ℝ → E} {k n : ℕ} {M : Value tiny} {u : ℝ → ℝ} {v : ℝ}

open Tame.OnStrip

def fractionDr (f : ℝ × ℝ → E) (z : ℝ × ℝ) := fderiv ℝ f z (0,1)

omit [CompleteSpace E] in
lemma fraction_deriv {z : ℝ × ℝ} (h : AnalyticAt ℝ f z) :
    HasDerivAt (fun w => f (z.1,w)) (fractionDr f z) z.2 :=
  h.differentiableAt.hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' _))

lemma strip_ceiling (h : ∀ w ∈ Icc (0:ℝ) 1, AnalyticAt ℝ f (0,w)) :
    ∃ u : ℝ → ℝ, Inside u ∧ ∀ᶠ s in tiny,
      ∀ w ∈ Icc (0:ℝ) 1, ‖f (s,w)-f (s,0)‖ ≤ ‖fractionDr f (s,u s)‖ := by
  have ha : ∀ᶠ s in tiny, ∀ w ∈ Icc (0:ℝ) 1, AnalyticAt ℝ f (s,w) :=
    tiny_limit.eventually (Tame.tube (P := fun z => AnalyticAt ℝ f z) isCompact_Icc
      (fun w hw => (h w hw).eventually_analyticAt))
  have he : ∀ᶠ s in tiny, ∃ v ∈ Icc (0:ℝ) 1, ∀ w ∈ Icc (0:ℝ) 1,
      ‖f (s,w)-f (s,0)‖ ≤ ‖fractionDr f (s,v)‖ := by
    filter_upwards [ha] with s hs
    have hc : ContinuousOn (fun w => ‖fractionDr f (s,w)‖) (Icc (0:ℝ) 1) := by
      intro w hw
      have ht : AnalyticAt ℝ (fractionDr f) (s,w) :=
        analytic_eval (hs _ hw).fderiv analyticAt_const
      exact (ht.continuousAt.comp (f := fun t => (s,t))
        (continuousAt_const.prodMk_nhds continuousAt_id)).norm.continuousWithinAt
    obtain ⟨v,hv,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
    refine ⟨v,hv,fun w hw => ?_⟩
    have hd := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun t => f (s,t)) (f' := fun t => fractionDr f (s,t))
      (fun t ht => (fraction_deriv (hs t ht)).hasDerivWithinAt)
      (fun _ ht => hmax (Ico_subset_Icc_self ht)) w hw
    rw [sub_zero] at hd
    exact hd.trans (mul_le_of_le_one_right (norm_nonneg _) hw.2)
  obtain ⟨u,hu⟩ := select_eventually he
  exact ⟨u,hu.mono fun _ hs => hs.1,hu.mono fun _ hs => hs.2⟩

lemma strip_travel (h : ∀ w ∈ Icc (0:ℝ) 1, AnalyticAt ℝ f (0,w)) (hm : Solid M)
    (hd : ∀ w ∈ Icc (0:ℝ) 1, mag tiny (fun s => fractionDr f (s,w)) ≪ₐ M)
    (hu : Inside u) : mag tiny (fun s => f (s,u s)-f (s,0)) ≪ₐ M := by
  obtain ⟨a,ha,he⟩ := strip_ceiling h
  have hb : mag tiny (fun s => fractionDr f (s,a s)) ≪ₐ M :=
    strip_small (fun w hw => analytic_eval (h w hw).fderiv analyticAt_const) hm hd ha
  exact (below (mag_nn _ _) (mag_bound <| (he.and hu).mono fun _ hs => hs.1 _ hs.2)).faint hb

end Scale
end STLC3
