/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AnchorOffset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular
variable {m : ℕ} {X : System m} {i j : Label m} {x y p q : State}
  {a t r z b d u v C M D : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B H h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {A Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {T φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

namespace Offset
variable (O : Offset F X i Q b) (U : Anchor F X i W)

lemma axis : Leading O.d (U.T ∘ Q) (dual F (X.vertex i 0) W O.u) := by
  have he := O.eval U.time U.time₀ U.hold_t
  rwa [U.dt.fderiv] at he

lemma vertical : Leading O.d (U.Z ∘ Q) (F.Z O.u) := by
  have he := O.eval U.height U.height₀ U.hold_z
  rwa [U.dz.fderiv] at he

include U O
lemma dual_ne : dual F (X.vertex i 0) W O.u ≠ 0 := by
  rw [dual_eq]
  exact div_ne_zero (O.area_ne U.apart.ne) U.apart.symm

lemma dual_size : ‖F.P O.u‖ ≤ ‖F.P W‖ * |dual F (X.vertex i 0) W O.u| := by
  have hp : 0 < ‖F.P (X.vertex i 0)‖ := norm_pos_iff.mpr U.apart.ne
  apply le_of_mul_le_mul_right _ hp
  rw [← perpend O.ortho,mul_right_comm]
  have hm : area F O.u (X.vertex i 0) =
      area F W (X.vertex i 0) * dual F (X.vertex i 0) W O.u :=
    by rw [dual_eq,mul_div_cancel₀ _ (show area F W (X.vertex i 0) ≠ 0 from U.apart.symm)]
  change |area F O.u (X.vertex i 0)| ≤ _
  rw [hm,abs_mul]
  exact mul_le_mul_of_nonneg_right (det_le _ _) (abs_nonneg _)

lemma estimate (hb : 0 ≤ b) (hc : 2*b*‖F.P W‖ < C) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), |U.Z (Q s)| < C * |U.T (Q s)| := by
  apply (O.vertical U).norm_lt (O.axis U)
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  refine (O.height.trans (mul_le_mul_of_nonneg_left (O.dual_size U)
    (mul_nonneg zero_le_two hb))).trans_lt ?_
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right hc (abs_pos.mpr (O.dual_ne U))

lemma sign : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < area F W (X.vertex i 0) * U.T (Q s) *
    area F (radial Q s) (X.vertex i (Q s)) := by
  have ha := Leading.of_analytic (analyticAt_const (x := (0:ℝ))
    (v := area F W (X.vertex i 0)) (𝕜 := ℝ))
  apply ((ha.smul (O.axis U)).smul O.sweep).pos
  rw [smul_eq_mul,smul_eq_mul,dual_eq,mul_div_cancel₀ _ (show area F W (X.vertex i 0) ≠ 0
    from U.apart.symm),mul_left_comm]
  have h₀ : 0 < (O.d:ℝ) := by exact_mod_cast O.pos
  exact mul_pos h₀ (mul_self_pos.mpr (O.area_ne U.apart.ne))

end Offset
end MonotoneChart
end STLC3
