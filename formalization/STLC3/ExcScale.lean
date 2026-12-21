/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PairKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hinge
open Times

lemma exc_window {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (F U L M b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {S t l : ℝ}, 0 ≤ S → 0 < t → 0 < l → S*t < δ →
      F*S*(U*t) ≤ r/2 ∧ L * (M*l) * S + b * l * S < c * l / t * (r/2)^2 := by
  have ht : ∀ᶠ x in 𝓝 (0:ℝ), F*U*x < r/2 ∧ (L*M+b)*x < c*(r/2)^2 := by
    apply Eventually.and
    · exact (show ContinuousAt (fun x : ℝ => F*U*x) 0 by fun_prop).eventually
        (gt_mem_nhds (by simp; positivity))
    exact (show ContinuousAt (fun x : ℝ => (L*M+b)*x) 0 by fun_prop).eventually
      (gt_mem_nhds (by simp; positivity))
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff_ball.mp ht
  refine ⟨δ,hδ,?_⟩
  intro S t l hS ht hl hst
  obtain ⟨h₁,h₂⟩ := hh (S*t) (by
    rwa [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hS ht.le)])
  refine ⟨by linarith only [h₁],?_⟩
  rw [div_mul_eq_mul_div,lt_div_iff₀ ht]
  linarith only [mul_lt_mul_of_pos_right h₂ hl]

variable {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α] {n : ℕ}
    {A : Data (Fin n) (Times n)} {P : Pairs α (Fin n)} {j : α ↪ Fin n}
    {r R S M U : ℝ} {l d : Times n}

theorem Pairs.Picks.norm_estimate (hp : P.Picks j r) (h : Standard A)
    (hr : 0 ≤ r) (hR : 0 ≤ R) (hU : 0 ≤ U)
    (hv : ∀ k, 0 ≤ A.speed k ∧ A.speed k ≤ U * d k) (ht : 0 < longest j d)
    (hc : P.Coefficients l R S M)
    (hw : Pairs.factor α R * S * (U * longest j d) ≤ r/2)
    (x : EuclideanSpace ℝ α) :
    r/2 * ‖x‖ ≤ ‖select j (P.combine A x)‖ := by
  refine hp.lower_bound h hr (mul_nonneg hR (zero_le_one.trans hc.big)) hc.coeff
    (mul_nonneg hU ht.le) ?_ hw x
  intro a
  rw [abs_of_nonneg (hv _).1]
  exact (hv _).2.trans (mul_le_mul_of_nonneg_left (le_longest _ _ a) hU)

end Hinge
end STLC3
