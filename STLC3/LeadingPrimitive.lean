/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Leading
variable {k : ℕ} {g : ℝ → ℝ} {c : ℝ}

lemma primitive (ha : AnalyticAt ℝ g 0) (hz : g 0 = 0) (h : Leading k (_root_.deriv g) c) :
    Leading (k+1) g (c / ((k:ℝ)+1)) := by
  have hh : ∃ v, Leading (k+1) g v := by
    induction k generalizing c with
    | zero => exact ⟨_,of_deriv ha hz ha.differentiableAt.hasDerivAt⟩
    | succ k ih =>
      obtain ⟨v,hv⟩ := ih (h.mono (Nat.lt_succ_self k))
      have he := hv.deriv.unique (h.mono (Nat.lt_succ_self k))
      rw [smul_eq_mul] at he
      rw [(mul_eq_zero.mp he).resolve_left (by positivity)] at hv
      exact hv.upgrade
  obtain ⟨v,hv⟩ := hh
  rw [h.unique hv.deriv,smul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]
  exact hv

lemma primitive_zero (ha : AnalyticAt ℝ g 0) (hz : g 0 = 0)
    (h : ∀ᶠ s in 𝓝 0, _root_.deriv g s = 0) : ∀ᶠ s in 𝓝 0, g s = 0 := by
  obtain ⟨d,hd,he⟩ := Metric.eventually_nhds_iff_ball.mp (h.and ha.eventually_analyticAt)
  filter_upwards [ball_mem_nhds (0:ℝ) hd] with s hs
  exact (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℝ) d).isPreconnected
    (fun _ ht => (he _ ht).2.differentiableAt.differentiableWithinAt)
    (fun _ ht => (he _ ht).1) hs (mem_ball_self hd)).trans hz

end Leading
end STLC3
