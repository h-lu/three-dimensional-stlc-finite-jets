/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DurationMask

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace SecondOrder
open Quadratic

variable {E A V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {a : A} {v : V} {z : E → A × V}

lemma slice_eq {f : A × V → W} (h : AnalyticAt ℝ f (a,v)) (w : V) :
    fderiv ℝ (fun x => f (a,x)) v w = fderiv ℝ f (a,v) (0,w) :=
  DFunLike.congr_fun (h.differentiableAt.hasFDerivAt.comp
    (f := fun x => (a,x)) v ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).fderiv w

lemma slice_second {f : A × V → ℝ} (h : AnalyticAt ℝ f (a,v)) (w u : V) :
    hessian (fun x => f (a,x)) v w u = hessian f (a,v) (0,w) (0,u) := by
  have hf : AnalyticAt ℝ (fun x => f (a,x)) v :=
    h.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hd := hf.fderiv.differentiableAt.hasFDerivAt.clm_apply (hasFDerivAt_const u v)
  have hl : AnalyticAt ℝ (fun x => fderiv ℝ f x (0,u)) (a,v) :=
    analytic_eval h.fderiv analyticAt_const
  have he := hl.differentiableAt.hasFDerivAt.comp (f := fun x => (a,x)) v
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  have ht : Tendsto (fun x => (a,x)) (𝓝 v) (𝓝 (a,v)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  have he' := he.congr_of_eventuallyEq (f₁ := fun x => fderiv ℝ (fun y => f (a,y)) x u)
    ((ht.eventually h.eventually_analyticAt).mono (fun _ h => slice_eq h u))
  have h₂ := h.fderiv.differentiableAt.hasFDerivAt.clm_apply (hasFDerivAt_const (0,u) (a,v))
  have heq := DFunLike.congr_fun (hd.unique he') w
  rw [ContinuousLinearMap.comp_apply,h₂.fderiv] at heq
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,ContinuousLinearMap.id_apply,zero_apply,
    map_zero,add_apply,zero_add,ContinuousLinearMap.flip_apply,hessian] using heq

lemma slice_linear [CompleteSpace W] {f : A × V → W}
    (hf : AnalyticAt ℝ f (z 0)) (hz : AnalyticAt ℝ z 0) :
    LinearFamily (fun y => fderiv ℝ (fun x => f ((z y).1,x)) (z y).2) := by
  intro u hu
  have hh : AnalyticAt ℝ (fun y => fderiv ℝ f (z y) (0,u y)) 0 :=
    analytic_eval (hf.fderiv.comp hz) (analyticAt_const.prod hu)
  apply hh.congr
  filter_upwards [hz.continuousAt.tendsto.eventually hf.eventually_analyticAt] with y hy
  exact (slice_eq hy (u y)).symm

lemma slice_bilinear {f : A × V → ℝ} (hf : AnalyticAt ℝ f (z 0)) (hz : AnalyticAt ℝ z 0) :
    BilinearFamily (fun y => hessian (fun x => f ((z y).1,x)) (z y).2) := by
  intro u v hu hv
  have hh : AnalyticAt ℝ (fun y => hessian f (z y) (0,u y) (0,v y)) 0 :=
    analytic_eval (analytic_eval (hf.fderiv.fderiv.comp hz)
      (analyticAt_const.prod hu)) (analyticAt_const.prod hv)
  apply hh.congr
  filter_upwards [hz.continuousAt.tendsto.eventually hf.eventually_analyticAt] with y hy
  exact (slice_second hy (u y) (v y)).symm

end SecondOrder
end STLC3
