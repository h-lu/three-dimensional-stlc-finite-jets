/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GroupScale
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace SecondOrder

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {u : E → A} {U : E →L[ℝ] A} {w : E} {f : A × E → ℝ} {c : ℝ}

/-- The derivative along the kernel of the additional scale parameters
can be computed with these parameters held fixed. -/
lemma frozen_derivative (hu : HasFDerivAt u U 0) (hw : U w = 0)
    (hf : DifferentiableAt ℝ f (u 0,0))
    (h : HasDerivAt (fun s : ℝ => f (u 0,s • w)) c 0) :
    HasDerivAt (fun s : ℝ => f (u (0 + s • w),0 + s • w)) c 0 := by
  have ha : HasDerivAt (fun s : ℝ => u (0 + s • w)) 0 0 := by
    have hu' : HasFDerivAt u U (0 + (0:ℝ) • w) := by simpa
    have hh := hu'.comp_hasDerivAt 0 (along 0 w 0)
    rwa [hw] at hh
  have hb : HasDerivAt (fun s : ℝ => s • w) w 0 := by simpa using along 0 w 0
  have hd : HasDerivAt (fun s : ℝ => (u 0,s • w)) (0,w) 0 := by
    simpa using ((hasFDerivAt_const (𝕜 := ℝ) (u 0) (0:ℝ)).prodMk hb.hasFDerivAt).hasDerivAt
  have hc : HasDerivAt (fun s : ℝ => (u (0+s • w),0+s • w)) (0,w) 0 := by
    simpa using (ha.hasFDerivAt.prodMk (along 0 w 0).hasFDerivAt).hasDerivAt
  have hf₁ : DifferentiableAt ℝ f (u 0,(0:ℝ) • w) := by simpa
  have hf₂ : DifferentiableAt ℝ f (u (0 + (0:ℝ) • w),0 + (0:ℝ) • w) := by simpa
  have he := h.unique (hf₁.hasFDerivAt.comp_hasDerivAt 0 hd)
  simp only [zero_smul] at he
  rw [he]
  simpa only [Function.comp_def,zero_smul,add_zero] using hf₂.hasFDerivAt.comp_hasDerivAt 0 hc

variable {D : ℕ}

def restricted (q : E →L[ℝ] State) (p : E →L[ℝ] (Plane →L[ℝ] ℝ))
    (y : E →L[ℝ] Plane) (r : E →L[ℝ] ℝ × Times D) :=
  LinearMap.ker (q.prod (p.prod (y.prod r))).toLinearMap

lemma mem_restricted {q : E →L[ℝ] State} {p : E →L[ℝ] (Plane →L[ℝ] ℝ)}
    {y : E →L[ℝ] Plane} {r : E →L[ℝ] ℝ × Times D} :
    w ∈ restricted q p y r ↔ q w = 0 ∧ p w = 0 ∧ y w = 0 ∧ r w = 0 := by
  change (q w,p w,y w,r w) = (0,0,0,0) ↔ _
  simp

open Module
lemma rank_restricted [FiniteDimensional ℝ E] (q : E →L[ℝ] State)
    (p : E →L[ℝ] (Plane →L[ℝ] ℝ)) (y : E →L[ℝ] Plane) (r : E →L[ℝ] ℝ × Times D) :
    finrank ℝ E ≤ finrank ℝ (restricted q p y r) + (D+8) := by
  have h := codim_kernel (q.prod (p.prod (y.prod r))).toLinearMap
  simp only [finrank_prod,rank_plane_dual,show finrank ℝ State = 3 by simp [State],
    show finrank ℝ Plane = 2 by simp [Plane],show finrank ℝ (Times D) = D by simp [Times],
    Module.finrank_self] at h
  unfold restricted
  omega

end SecondOrder
end STLC3
