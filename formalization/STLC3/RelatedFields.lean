/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Statement
public import Mathlib.Analysis.Calculus.VectorField

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {E H G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E} {φ : E → H} {ψ : H → G} {V W : E → E} {U Z : H → H} {Y : G → G}

/-- Analytic map relating two vector fields as germs. -/
structure Relates (φ : E → H) (x : E) (V : E → E) (U : H → H) : Prop where
  analytic : AnalyticAt ℝ φ x
  eq : ∀ᶠ y in 𝓝 x, fderiv ℝ φ y (V y) = U (φ y)

namespace Relates

lemma atPoint (h : Relates φ x V U) : fderiv ℝ φ x (V x) = U (φ x) :=
  h.eq.self_of_nhds

lemma comp [CompleteSpace H] [CompleteSpace G] (h : Relates φ x V U) (k : Relates ψ (φ x) U Y) :
    Relates (ψ ∘ φ) x V Y := by
  have he := h.analytic.continuousAt.tendsto
  refine ⟨k.analytic.comp h.analytic,?_⟩
  filter_upwards [h.eq,he.eventually k.eq,h.analytic.eventually_analyticAt,
    he.eventually k.analytic.eventually_analyticAt] with y hy ky hφ hψ
  rw [fderiv_comp y hψ.differentiableAt hφ.differentiableAt,
    ContinuousLinearMap.comp_apply,hy,ky,Function.comp_apply]

lemma congr {g : E → H} (h : Relates φ x V U) (e : φ =ᶠ[𝓝 x] g) :
    Relates g x V U := by
  refine ⟨h.analytic.congr e,?_⟩
  filter_upwards [h.eq,e.eventuallyEq_nhds] with y hy he
  rw [← he.fderiv_eq,← he.eq_of_nhds,hy]

lemma smul (h : Relates φ x V U) (d : ℝ) : Relates φ x (d • V) (d • U) := by
  refine ⟨h.analytic,?_⟩
  filter_upwards [h.eq] with y hy
  rw [Pi.smul_apply,Pi.smul_apply,map_smul,hy]

lemma lie [CompleteSpace H] (h : Relates φ x V U) (k : Relates φ x W Z)
    (hv : DifferentiableAt ℝ V x) (hw : DifferentiableAt ℝ W x)
    (hu : DifferentiableAt ℝ U (φ x)) (hz : DifferentiableAt ℝ Z (φ x)) :
    fderiv ℝ φ x (VectorField.lieBracket ℝ V W x) =
      VectorField.lieBracket ℝ U Z (φ x) := by
  have e : (fun y => fderiv ℝ φ y (V y)) =ᶠ[𝓝 x] U ∘ φ := h.eq
  have a : (fun y => fderiv ℝ φ y (W y)) =ᶠ[𝓝 x] Z ∘ φ := k.eq
  rw [VectorField.fderiv_apply_lieBracket (n := 2) h.analytic.contDiffAt (by simp) hv hw,
    a.fderiv_eq,e.fderiv_eq,fderiv_comp x hz h.analytic.differentiableAt,
    fderiv_comp x hu h.analytic.differentiableAt,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,h.atPoint,k.atPoint]
  rfl

end Relates
end STLC3
