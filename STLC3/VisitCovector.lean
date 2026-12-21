/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Visit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K)

variable {f}
namespace Visit
variable (w : f.Visit)

def p (s : ℝ) : Axis :=
  (f.covector (w.base s)).comp
    ((fderiv ℝ (flow i X) (w.post s,w.q s)).comp (ContinuousLinearMap.inr ℝ (Times n) State))

def pz (s : ℝ) : ℝ := w.p s (F.point 0 1)

lemma p_apply (s : ℝ) (v : State) :
    w.p s v = f.covector (w.base s) (fderiv ℝ (flow i X) (w.post s,w.q s) (0,v)) := rfl

lemma p_analytic : AnalyticAt ℝ w.p 0 := by
  let R := (ContinuousLinearMap.compL ℝ State (Times n × State) State).flip
    (ContinuousLinearMap.inr ℝ (Times n) State)
  have hh := (R.analyticAt _).comp ((flow_analytic i X).fderiv.comp_of_eq
    (w.post_analytic.prod w.q_analytic) (Prod.ext w.post_zero w.q_zero))
  exact ((ContinuousLinearMap.compL ℝ State State ℝ).analyticAt_bilinear _).comp
    ((f.covector_analytic.comp_of_eq w.analytic w.zero).prod hh)

lemma p_zero : w.p 0 = f.covector 0 := by
  ext v
  have hi := (push_id i X (fun _ => v)).self_of_nhds
  simp only [push,show ((0:Times n),(0:State)) = 0 from rfl,
    undo_zero] at hi
  rw [w.p_apply,w.zero,w.post_zero,w.q_zero]
  exact congrArg (f.covector 0) hi

lemma pz_analytic : AnalyticAt ℝ w.pz 0 := analytic_eval w.p_analytic analyticAt_const

lemma pz_zero : w.pz 0 = 1 := by simp [pz,w.p_zero,covector,Frame.normal]

lemma pz_limit : Tendsto w.pz (𝓝[>] 0) (𝓝 1) := by
  simpa only [w.pz_zero] using w.pz_analytic.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))

/-- Vary the prefix, including the source, with the suffix held fixed. -/
lemma freeze_suffix :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝 s,
      flow i X (w.post s,w.q r) = f.surface (w.base r,w.pre r+w.post s) := by
  have hh := w.split_limit.eventually (divided_flow i X w.index).eventually_nhds
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,right_open w.chosen,
    w.regular.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    w.start_analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with s hs hd hu ha
  have ht := hu.continuousAt.tendsto.prodMk_nhds
    ((tendsto_const_nhds (x := w.post s)).prodMk_nhds ha.continuousAt.tendsto)
  filter_upwards [ht.eventually hs,hd] with r he hr
  exact he ⟨hr.2.2.1,hd.self_of_nhds.2.2.2⟩

lemma transport :
    ∀ᶠ s in 𝓝[>] (0:ℝ), w.p s (radial w.q s) =
      f.covector (w.base s) (fderiv ℝ f.surface (f.center (w.base s))
        (radial w.base s,radial w.pre s)) := by
  have ht := (w.post_analytic.prod w.q_analytic).continuousAt.tendsto
  rw [w.post_zero,w.q_zero] at ht
  filter_upwards [w.freeze_suffix,w.right.eventually f.moving_regular,
    (ht.eventually (flow_analytic i X).eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
    w.q_analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    w.regular.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    w.analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with s he hr ha hq hu hb
  have hl := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s (w.post s)).prodMk hq.differentiableAt.hasDerivAt)
  have hh : AnalyticAt ℝ f.surface (w.base s,w.pre s + w.post s) := by
    rw [w.full]; exact hr.analytic
  have hd := hh.differentiableAt.hasFDerivAt.comp_hasDerivAt s
    (hb.differentiableAt.hasDerivAt.prodMk (hu.differentiableAt.hasDerivAt.add_const (w.post s)))
  have hf := hl.unique (hd.congr_of_eventuallyEq he)
  rw [w.full] at hf
  have hv : ((0:Times n),radial w.q s) = s • ((0:Times n),deriv w.q s) := by simp [radial]
  rw [w.p_apply,hv,map_smul,hf,← map_smul]
  rfl

end Visit
end Hierarchy.Family
end STLC3
