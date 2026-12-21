/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RayRapid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Leading

variable {f : ℝ → ℝ} {k : ℕ} {c ε : ℝ}

lemma monomial (k : ℕ) (c : ℝ) : Leading k (fun t => c*t^k) c :=
  ⟨_,analyticAt_const,rfl,Eventually.of_forall (fun _ => mul_comm _ _)⟩

lemma increasing (h : Leading k f c) (hk : 0 < k) (hc : 0 < c) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), StrictMonoOn f (Icc 0 s) := by
  cases k with
  | zero => exact (Nat.lt_irrefl 0 hk).elim
  | succ k =>
    obtain ⟨r,hr,h₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (h.deriv.pos (by rw [smul_eq_mul]; positivity))
    obtain ⟨δ,hδ,h₂⟩ := Metric.eventually_nhds_iff_ball.mp h.analytic.eventually_analyticAt
    filter_upwards [Ioo_mem_nhdsGT hr,Ioo_mem_nhdsGT hδ] with s hs hs'
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro t ht
      have ht' : t ∈ ball (0:ℝ) δ := by
        rw [mem_ball,dist_zero_right,Real.norm_of_nonneg ht.1]
        exact ht.2.trans_lt hs'.2
      exact (h₂ t ht').continuousAt.continuousWithinAt
    rw [interior_Icc]
    exact fun _ ht => h₁ ⟨ht.1,ht.2.trans hs.2⟩

/-- Relative estimate even at an arbitrarily small separation of the
two parameters. No lower bound on s-t occurs. -/
theorem secant (h : Leading k f c) (hk : 0 < k) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ t ∈ Icc 0 s,
      |(f s - f t) - c*(s^k-t^k)| ≤ ε*(s^k-t^k) := by
  have hl := (h.sub (monomial k (c-ε))).increasing hk (by linarith)
  have hu := ((monomial k (c+ε)).sub h).increasing hk (by linarith)
  filter_upwards [hl,hu,self_mem_nhdsWithin] with s hs hs' h₀ t ht
  have h₁ := hs.monotoneOn ht (right_mem_Icc.mpr (show 0 < s from h₀).le) ht.2
  have h₂ := hs'.monotoneOn ht (right_mem_Icc.mpr (show 0 < s from h₀).le) ht.2
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

end Leading

namespace RayHeight

variable {k n : ℕ} {x : ℝ}

lemma decay (k : ℕ) (hx : x ∈ Icc (0:ℝ) 1) :
    1-x^k ≤ k * (1-x) := by
  have hh := one_add_mul_le_pow (show -2 ≤ x-1 by linarith [hx.1]) k
  rw [show 1+(x-1) = x by ring] at hh
  linarith

lemma compare_powers (hk : 0 < k) (hn : 0 < n) (hx : x ∈ Icc (0:ℝ) 1) :
    (1-x^n)/n ≤ 1-x^k ∧ 1-x^k ≤ k * (1-x^n) := by
  constructor
  · rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)),mul_comm]
    exact (decay n hx).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (pow_le_of_le_one hx.1 hx.2 hk.ne') _) (by positivity))
  exact (decay k hx).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (pow_le_of_le_one hx.1 hx.2 hn.ne') _) (by positivity))

lemma ratio {x y : ℝ} (hx : 0 < x) (_hy : y ∈ Icc 0 x) (n : ℕ) :
    x^n-y^n = (1-(y/x)^n)*x^n := by
  rw [div_pow,sub_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero n hx.ne')]

lemma ratio_mem {x y : ℝ} (hx : 0 < x) (hy : y ∈ Icc 0 x) : y/x ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg hy.1 hx.le,(div_le_one hx).mpr hy.2⟩

end RayHeight
end STLC3
