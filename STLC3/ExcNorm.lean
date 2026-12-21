/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TimePairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hinge
open Times

variable {α : Type*} [Fintype α] {r : ℝ}

lemma diagonal_lower {x y : EuclideanSpace ℝ α} {c : α → ℝ}
    (hr : 0 ≤ r) (hc : ∀ a, r ≤ |c a|) (hy : ∀ a, y a = x a * c a) :
    r * ‖x‖ ≤ ‖y‖ := by
  apply (sq_le_sq₀ (mul_nonneg hr (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow,norm_sq,norm_sq,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [hy,mul_pow,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa using pow_le_pow_left₀ hr (hc a) 2

lemma norm_bound {x : EuclideanSpace ℝ α} (hr : 0 ≤ r) (h : ∀ a, |x a| ≤ r) :
    ‖x‖ ≤ Real.sqrt (Fintype.card α) * r := by
  rw [EuclideanSpace.norm_eq,← Real.sqrt_sq hr,← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _a : α, r^2 := Finset.sum_le_sum (fun a _ => by
      rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h a) _)
    _ = _ := by simp

namespace Pairs
variable {n : ℕ} [LinearOrder α] {P : Pairs α (Fin n)}
    {A : Data (Fin n) (Times n)} {j : α ↪ Fin n} {R S T : ℝ}

def factor (α : Type*) [Fintype α] (R : ℝ) :=
  Real.sqrt (Fintype.card α) * Fintype.card α * R

theorem Picks.lower_bound (hp : P.Picks j r) (h : Standard A) (hr : 0 ≤ r)
    (hs : 0 ≤ R*S) (hσ : ∀ a, |P.σ a| ≤ R*S) (ht : 0 ≤ T)
    (hv : ∀ a, |A.speed (j a)| ≤ T) (hsmall : factor α R * S * T ≤ r/2)
    (x : EuclideanSpace ℝ α) :
    r/2 * ‖x‖ ≤ ‖select j (P.combine A x)‖ := by
  let y : EuclideanSpace ℝ α := WithLp.toLp 2 (fun a => x a * P.localCoeff a (j a))
  have hy : r * ‖x‖ ≤ ‖y‖ := diagonal_lower hr hp.lower (fun _ => rfl)
  let z := select j (P.combine A x)
  have hz : ‖y-z‖ ≤ r/2 * ‖x‖ := by
    have hu (a) : |(y-z) a| ≤ Fintype.card α * (R*S) * ‖x‖ * T := by
      change |x a * P.localCoeff a (j a) - P.combine A x (j a)| ≤ _
      rw [hp.entry h,sub_add_cancel_right,abs_neg,abs_mul]
      exact mul_le_mul (prefix_bound hs hσ _ _) (hv a) (abs_nonneg _) (by positivity)
    apply (norm_bound (by positivity : 0 ≤ (Fintype.card α:ℝ) * (R*S) * ‖x‖ * T) hu).trans
    calc
      _ = factor α R * S * T * ‖x‖ := by unfold factor; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  change r/2 * ‖x‖ ≤ ‖z‖
  linarith only [hy,hz,norm_le_norm_sub_add y z]

end Pairs
end Hinge
end STLC3
