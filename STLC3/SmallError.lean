/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SmallMarked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

open Tame.Radius
variable {j k β : ℚ} {ε η : ℝ} {U D : ℝ → ℝ}

/-- A height error of smaller order than the mass rate is uniformly
affordable at every endpoint in the working annulus. -/
theorem small_error (A : Study) (hf : Puiseux f) (hg : Puiseux g) (hj : 0 < j)
    (hη : 0 < η) (ht : Tendsto (fun x => (g x-f x)/x^(j:ℝ)) (𝓝[>] 0) (𝓝 0)) :
    Tiny fun ε p => ∀ x ∈ Icc p (4*p),
      ‖A.frame.ray A.dir g x - A.frame.ray A.dir f x‖ ≤ η*(p^(j:ℝ)*ε) := by
  let K := (4:ℝ)^(j:ℝ) * A.frame.invNorm
  have hk := one.div (one.sub hg.known hf.known) (Puiseux.power hj).known
  have hl := ht.const_mul (K/η)
  rw [mul_zero] at hl
  apply (Tiny.limit (one.mul (one.const (K/η)) hk) hl).interval.mono
  intro ε p hε hp hh x hx
  have hx₀ := hp.trans_le hx.1
  have hs := hh x hx
  have hk₀ : 0 ≤ K := mul_nonneg (by positivity) A.frame.invNorm_nonneg
  have h₁ := Real.rpow_pos_of_pos hx₀ (j:ℝ)
  rw [abs_mul,abs_of_nonneg (div_nonneg hk₀ hη.le),abs_div,abs_of_pos h₁,
    div_mul_div_comm,div_le_iff₀ (mul_pos hη h₁)] at hs
  have h₂ := Real.rpow_le_rpow hx₀.le hx.2 (by exact_mod_cast hj.le : (0:ℝ) ≤ j)
  rw [Real.mul_rpow (by norm_num) hp.le] at h₂
  rw [ray_at _ _ hx₀.le,ray_at _ _ hx₀.le]
  apply (A.at_sub ..).trans
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 4) (j:ℝ))
  unfold K at hs
  linarith only [hs,mul_le_mul_of_nonneg_left h₂ (mul_pos hε hη).le]

end Study
end System
end STLC3
