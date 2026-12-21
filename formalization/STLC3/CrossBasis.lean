/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CrossLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Crossing
variable {a b t u v x y z T σ : ℝ} {g h p q : ℝ → ℝ} {s : Set ℝ}

open Turn
variable {F : Frame} {p₁ p₂ p₃ : State → ℝ} {π : State → Plane}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : E →L[ℝ] Plane}
    {U V : E → ℝ} {e : E}

variable {u₀ v₀ w₀ : Plane} {γ : ℝ → Plane} {η : ℝ}

def side (u : Plane) : Plane →L[ℝ] ℝ :=
  u 0 • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ) -
  u 1 • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)

lemma side_eq (u v : Plane) : side u v = det u v := rfl

def line (F : Frame) (u : Plane) : Axis := (side u).comp F.P
lemma line_eq (F : Frame) (u : Plane) (x : State) : line F u x = det u (F.P x) := rfl

lemma line_level (F : Frame) (u : Plane) : Level F (line F u) := by
  refine ⟨(line F u).analyticAt _,map_zero _,?_⟩
  rw [(line F u).hasFDerivAt.fderiv]
  simp [line]

lemma row_line (F : Frame) (u : Plane) : row F (line F u) = side u := by
  ext x
  rw [row,(line F u).hasFDerivAt.fderiv]
  simp [line]

lemma wedge_line (F : Frame) (u : Plane) (p : State → ℝ) :
    wedge F (line F u) p = -row F p u := by
  have he : row F p u = u 0*row F p (basis 0)+u 1*row F p (basis 1) := by
    conv => lhs; arg 2; rw [basis_decomp u]
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rw [wedge,row_line,side_eq,side_eq,he]
  simp [det,basis]
  ring

lemma side_pair (h : det v₀ u₀ ≠ 0) (hx : side v₀ w₀ = 0) (hy : side u₀ w₀ = 0) :
    w₀ = 0 := by
  rw [side_eq,det] at hx hy
  ext i
  change w₀ i = 0
  apply (mul_eq_zero.mp (show det v₀ u₀ * w₀ i = 0 by
    unfold det
    fin_cases i
    · change _ * w₀ 0 = 0
      linear_combination u₀ 0 * hx - v₀ 0 * hy
    change _ * w₀ 1 = 0
    linear_combination u₀ 1 * hx - v₀ 1 * hy)).resolve_left h

/-- A line transverse both to the fixed cut and to a prescribed
nonzero horizontal differential. -/
lemma transversal (hu : u₀ ≠ 0) {L : Plane →L[ℝ] ℝ} (hl : L ≠ 0) :
    ∃ v : Plane, det v u₀ ≠ 0 ∧ L v ≠ 0 := by
  obtain ⟨w,hw⟩ : ∃ w, L w ≠ 0 := by
    by_contra! he
    exact hl (ContinuousLinearMap.ext he)
  obtain ⟨v,hv⟩ : ∃ v, det v u₀ ≠ 0 := by
    by_contra! he
    have h₁ := he (basis 0)
    have h₂ := he (basis 1)
    simp [det,basis] at h₁ h₂
    exact hu (by rw [basis_decomp u₀,h₁,h₂,zero_smul,zero_smul,zero_add])
  by_cases hv' : L v = 0
  · by_cases hw' : det w u₀ = 0
    · refine ⟨v+w,?_,by simpa [hv'] using hw⟩
      rw [det_swap,det_add,det_swap v u₀,det_swap w u₀,hw']
      simpa using hv
    exact ⟨w,hw',hw⟩
  exact ⟨v,hv,hv'⟩

end Crossing
end STLC3
