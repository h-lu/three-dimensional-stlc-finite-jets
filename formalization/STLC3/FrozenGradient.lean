/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProjectionBound

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace SecondOrder
variable {E Y J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup J] [NormedSpace ℝ J]
    {f : Y × E → ℝ} {q : J → Y} {t : J → E} {r : J} {w : J}
    {Q : J →L[ℝ] Y} {A : J →L[ℝ] E}

def gradient (f : Y × E → ℝ) (v : E) (z : Y × E) :=
  fderiv ℝ (fun x => f (z.1,x)) z.2 v

lemma gradient_eq {z : Y × E} (hf : AnalyticAt ℝ f z) (v : E) :
    gradient f v z = fderiv ℝ f z (0,v) := by
  have he := hf.differentiableAt.hasFDerivAt.comp (f := fun x => (z.1,x)) z.2
    ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  exact DFunLike.congr_fun he.fderiv v

lemma analytic_gradient {z : Y × E} (hf : AnalyticAt ℝ f z) (v : E) :
    AnalyticAt ℝ (gradient f v) z :=
  (analytic_eval hf.fderiv (analyticAt_const (v := (0,v)))).congr
    (hf.eventually_analyticAt.mono (fun _ h => (gradient_eq h v).symm))

/-- Moving the auxiliary data has no first-order effect along directions
in the kernel of its differential. Thus the derivative of the duration
gradient in those directions is given by the frozen Hessian. -/
theorem frozen (hq : HasFDerivAt q Q r) (ht : HasFDerivAt t A r)
    (hf : AnalyticAt ℝ f (q r,t r)) (hw : Q w = 0) (v : E) :
    HasDerivAt (fun s : ℝ => gradient f v (q (r+s • w),t (r+s • w)))
      (hessian (fun x => f (q r,x)) (t r) (A w) v) 0 := by
  have hg := (analytic_gradient hf v).differentiableAt.hasFDerivAt
  have h₁ := hg.comp r (hq.prodMk ht)
  have h₂ := hg.comp (t r) ((hasFDerivAt_const (q r) (t r)).prodMk (hasFDerivAt_id _))
  have h₃ : AnalyticAt ℝ (fun x => f (q r,x)) (t r) :=
    hf.comp (f := fun x => (q r,x)) (analyticAt_const.prod analyticAt_id)
  have h₄ := h₃.fderiv.differentiableAt.hasFDerivAt.clm_apply (hasFDerivAt_const v (t r))
  have he : fderiv ℝ (gradient f v) (q r,t r) (0,A w) =
      hessian (fun x => f (q r,x)) (t r) (A w) v := by
    have h₂' : HasFDerivAt (fun x => gradient f v (q r,x)) _ (t r) := h₂
    have h₄' : HasFDerivAt (fun x => gradient f v (q r,x)) _ (t r) := h₄
    have hh := DFunLike.congr_fun (h₂'.unique h₄') (A w)
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
      zero_apply,ContinuousLinearMap.id_apply,add_apply,map_zero,zero_add,
      ContinuousLinearMap.flip_apply,hessian] using hh
  have h₁' : HasFDerivAt (fun y => gradient f v (q y,t y))
      ((fderiv ℝ (gradient f v) (q r,t r)).comp (Q.prod A)) (r+(0:ℝ) • w) := by
    rw [zero_smul,add_zero]
    exact h₁
  have hh := h₁'.comp_hasDerivAt 0 (along r w 0)
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,hw,he] at hh
  exact hh

end SecondOrder
end STLC3
