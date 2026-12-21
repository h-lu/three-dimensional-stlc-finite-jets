/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Implicit
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- An analytic fixed point from contraction in the unknown at the
central parameter. No analyticity of any approximating iterates is required. -/
theorem analytic_contraction {f : E × H → H} {c : ℝ}
    (hf : AnalyticAt ℝ f 0) (h₀ : f 0 = 0) (hc : 0 ≤ c) (hc' : c < 1)
    (hl : ∀ᶠ y in 𝓝 (0:H), ‖f (0,y)‖ ≤ c * ‖y‖) :
    ∃ g : E → H, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      ∀ᶠ x in 𝓝 (0:E), g x = f (x,g x) := by
  let D := fderiv ℝ f 0
  let A := ContinuousLinearMap.inr ℝ E H
  have hd : HasFDerivAt f D 0 := hf.differentiableAt.hasFDerivAt
  have hd' := (show HasFDerivAt f D (A 0) by rwa [map_zero]).comp 0 A.hasFDerivAt
  have hb : ‖D.comp A‖ ≤ c := by
    apply hd'.le_of_lip' hc
    simp only [Function.comp_apply,map_zero,h₀,sub_zero]
    exact hl
  let L := ContinuousLinearEquiv.ofUnit (Units.oneSub (D.comp A) (hb.trans_lt hc'))
  let P := ContinuousLinearMap.snd ℝ E H
  let M := L.symm.toContinuousLinearMap.comp (P-D)
  have hM (y : H) : M (0,y) = y := L.symm_apply_apply y
  let F := fun p : E × H => (p.1,L.symm (p.2 - f p))
  have hF : AnalyticAt ℝ F 0 :=
    (analytic_fst _).prod ((L.symm.toContinuousLinearMap.analyticAt _).comp
      ((analytic_snd _).sub hf))
  have hF₀ : F 0 = 0 := by simp [F,h₀]
  have hFd : HasFDerivAt F (triangular M hM).toContinuousLinearMap 0 :=
    hasFDerivAt_fst.prodMk (L.symm.toContinuousLinearMap.hasFDerivAt.comp 0
      (P.hasFDerivAt.sub hd))
  obtain ⟨G,hG,hG₀,hi,_⟩ := analytic_inverse hF hFd
  rw [hF₀] at hG hG₀ hi
  let J := ContinuousLinearMap.inl ℝ E H
  refine ⟨fun x => (G (J x)).2,(analytic_snd _).comp
    (hG.comp_of_eq (J.analyticAt _) (map_zero J)),by simp [hG₀],?_⟩
  filter_upwards [(J.continuous.tendsto 0).eventually (by rwa [map_zero] :
    ∀ᶠ p in 𝓝 (J 0), F (G p) = p)] with x hx
  have he : (G (J x)).1 = x := congrArg Prod.fst hx
  have hh : L.symm ((G (J x)).2 - f (G (J x))) = 0 := congrArg Prod.snd hx
  rw [show (x,(G (J x)).2) = G (J x) from Prod.ext he.symm rfl]
  exact sub_eq_zero.mp (L.symm.injective (hh.trans (map_zero _).symm))

end STLC3
