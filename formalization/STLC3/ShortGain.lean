/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ArcProtected
public import STLC3.ShortMenu
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation STLC3.System System.Cut Motion Motion.Profile

variable {n : ℕ} {X : System n} {M : Pattern} {x y e : State}
    {K B τ C η ε σ c b w ρ s t r m : ℝ} {f a k : ℝ → ℝ}

variable {R R' : Move} {Z : Axis} {μ δ δ' : ℝ} {ι : Type} {V : Ultrafilter ι} {D : Duo X}
    {J : ι → Space → State} {W : ι → Row} {scale height d : ι → ℝ}
    {Q : ι → ℝ → State}

variable {F : Frame} {α : ℝ} {q : ℝ → State} {p : ℝ → ℝ}


lemma deficit (ha : 0 ≤ α) (hε : F.penaltyNorm α * ε ≤ 1/2) (hm : 0 ≤ m)
    (he : ‖y-x-m • F.point 0 1‖ ≤ ε*m) :
    m/2 ≤ F.gain α x y ∧ ‖x-y‖ ≤ (ε+‖F.point 0 1‖)*m := by
  have hc : ‖x-y + m • F.point 0 1‖ ≤ ε*m := by
    rw [show x-y+m • F.point 0 1 = -(y-x-m • F.point 0 1) by abel,norm_neg]
    exact he
  have hh := (F.cost_le ha _).trans
    (mul_le_mul_of_nonneg_left hc (F.penaltyNorm_nonneg ha))
  simp only [map_add,map_sub,map_smul,Frame.P_point,Frame.Z_point,smul_zero,add_zero,
    smul_eq_mul,mul_one] at hh
  constructor
  · unfold Frame.gain
    linarith only [hh,mul_le_mul_of_nonneg_right hε hm]
  rw [norm_sub_rev]
  have hi := norm_le_norm_sub_add (y-x) (m • F.point 0 1)
  rw [norm_smul,Real.norm_of_nonneg hm] at hi
  linarith only [hi,he]

lemma Hit.gain (ha : 0 ≤ α) (hε : F.penaltyNorm α * ε ≤ 1/2)
    (h : Hit R τ (F.point 0 1) ε (c*m) x y)
    {a b θ : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hsmall : θ*(2*(C/c)+(ε+‖F.point 0 1‖)) ≤ 1/2)
    (h₁ : a ≤ C*m) (h₂ : b ≤ C*m) :
    ∃ z, R (τ,x,z) ∧ θ*(a+b+‖z-y‖) ≤ F.gain α z y := by
  obtain ⟨z,hz,d,hd,hm,he⟩ := h
  obtain ⟨hl,hu⟩ := deficit ha hε hd he
  have hh : C*m ≤ (C/c)*d := by
    calc
      _ = C/c*(c*m) := by rw [← mul_assoc,div_mul_cancel₀ _ hc.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (div_nonneg hC hc.le)
  refine ⟨z,hz,le_trans ?_ hl⟩
  have hi : a+b+‖z-y‖ ≤ (2*(C/c)+(ε+‖F.point 0 1‖))*d := by
    linarith only [hh,h₁,h₂,hu]
  exact (mul_le_mul_of_nonneg_left hi hθ).trans
    (by rw [← mul_assoc]; linarith only [mul_le_mul_of_nonneg_right hsmall hd])

end Comparison
end STLC3
