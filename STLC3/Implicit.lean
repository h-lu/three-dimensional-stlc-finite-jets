/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AnalyticInverse
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


theorem scalar_inverse {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x)
    (hd : deriv f x ≠ 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g (f x) ∧ g (f x) = x ∧
      (∀ᶠ y in 𝓝 (f x), f (g y) = y) ∧ (∀ᶠ z in 𝓝 x, g (f z) = z) :=
  ⟨_, hf.analyticAt_localInverse hd, (hf.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds,
    hf.hasStrictDerivAt.eventually_right_inverse hd, hf.hasStrictDerivAt.eventually_left_inverse hd⟩

/-- The real positive k-th root, needed only as an analytic germ at a
strictly positive coefficient. -/
theorem root_germ {k : ℕ} (hk : 0 < k) {c : ℝ} (hc : 0 < c) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g c ∧ 0 < g c ∧ ∀ᶠ t in 𝓝 c, (g t)^k = t := by
  let a := c ^ (k:ℝ)⁻¹
  have ha : 0 < a := Real.rpow_pos_of_pos hc _
  have h₀ : a^k = c := Real.rpow_inv_natCast_pow hc.le hk.ne'
  have hf : AnalyticAt ℝ (fun t : ℝ => t^k) a := analyticAt_id.fun_pow k
  have hd : deriv (fun t : ℝ => t^k) a ≠ 0 := by
    rw [(hasDerivAt_pow k a).deriv]
    exact (mul_pos (by exact_mod_cast hk) (pow_pos ha _)).ne'
  obtain ⟨g, hg, he, hi, _⟩ := scalar_inverse hf hd
  rw [h₀] at hg he hi
  exact ⟨g, hg, he.symm ▸ ha, hi⟩

section
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

def triangular (L : E × H →L[ℝ] H) (h : ∀ y, L (0,y) = y) :
    (E × H) ≃L[ℝ] (E × H) := by
  have he (x : E) (y : H) : L (x,y) = L (x,0) + y := by
    simpa [h] using L.map_add (x,0) (0,y)
  exact
    { toFun := fun p => (p.1,L p)
      invFun := fun p => (p.1,p.2 - L (p.1,0))
      map_add' := fun x y => Prod.ext rfl (map_add _ _ _)
      map_smul' := fun c x => Prod.ext rfl (map_smul _ _ _)
      left_inv := by rintro ⟨x,y⟩; simp [he x y]
      right_inv := by rintro ⟨x,y⟩; dsimp; rw [he, add_sub_cancel]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- Analytic implicit solution after normalizing the limiting map in the
variable being solved for to the identity. The parameters are retained. -/
theorem implicit_id [CompleteSpace E] [CompleteSpace H] {f : E × H → H}
    (hf : AnalyticAt ℝ f 0) (h₀ : ∀ᶠ y in 𝓝 0, f (0,y) = y) :
    ∃ g : E × H → H, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      (∀ᶠ p in 𝓝 (0 : E × H), f (p.1, g p) = p.2) ∧
      (∀ᶠ p in 𝓝 (0 : E × H), g (p.1, f p) = p.2) := by
  let L := fderiv ℝ f 0
  let A := ContinuousLinearMap.inr ℝ E H
  have hd : HasFDerivAt f L 0 := hf.differentiableAt.hasFDerivAt
  have hL : ∀ y, L (0,y) = y := by
    have h₁ := (show HasFDerivAt f L (A 0) by rwa [map_zero]).comp 0 A.hasFDerivAt
    have h₂ : HasFDerivAt (f ∘ A) (ContinuousLinearMap.id ℝ H) 0 :=
      (hasFDerivAt_id _).congr_of_eventuallyEq h₀
    exact fun y => DFunLike.congr_fun (h₁.unique h₂) y
  let F := fun p : E × H => (p.1, f p)
  have hF : AnalyticAt ℝ F 0 := (analytic_fst _).prod hf
  have hF₀ : F 0 = 0 := Prod.ext rfl h₀.self_of_nhds
  have hFd : HasFDerivAt F (triangular L hL).toContinuousLinearMap 0 :=
    hasFDerivAt_fst.prodMk hd
  obtain ⟨G, hG, hG₀, hi, hi'⟩ := analytic_inverse hF hFd
  rw [hF₀] at hG hG₀ hi
  refine ⟨fun p => (G p).2, (analytic_snd _).comp hG, by simp [hG₀], ?_, ?_⟩
  · filter_upwards [hi] with p hp
    have he : (G p).1 = p.1 := (Prod.mk.inj (show ((G p).1,f (G p)) = (p.1,p.2) from hp)).1
    rw [← he, Prod.mk.eta]
    exact congrArg Prod.snd hp
  · filter_upwards [hi'] with p hp
    exact congrArg Prod.snd hp

end
end STLC3
