/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FullCone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace System
variable {m : ℕ} {X : System m} {s t : ℝ} {a b x z : State}

/-- Given an endpoint x from zero, use the **same** signal to reach b
from a nearby point. This is the inverse estimate of (2.4). -/
theorem inverse_step (B : Region X) (hX : X.drift 0 = 0)
    (ht : t < B.horizon) (hx : x ∈ X.reachable t) (hb : ‖b‖ + B.M * t ≤ B.r) :
    ∃ (w : Signal m) (q : ℝ → State), X.Solves w.val (q 0) t q ∧ q t = b ∧
      (∀ r ∈ Icc 0 t, ‖q r‖ ≤ B.r) ∧ ‖q 0 - (b - x)‖ ≤ B.K * (2 * ‖b - x‖) * t := by
  have ht0 : 0 ≤ t := by obtain ⟨_, h₁, h₂, _⟩ := hx; exact h₁.trans h₂
  obtain ⟨w, p, hp, he⟩ := exact_time B hX ht hx
  obtain ⟨q, hq, heq, hqB⟩ := B.solve_back ht0 (w.admissible _) hb (B.short_lip ht)
  refine ⟨w, q, hq, heq, hqB, ?_⟩
  have hi := hq.flow_increment hp B (w.admissible _) (B.short_lip ht) hqB
    (fun z hz => (hp.stays B (w.admissible _) (B.zero_small ht) z hz).le)
    (right_mem_Icc.mpr ht0) (left_mem_Icc.mpr ht0)
  rwa [hp.initial, sub_zero, heq, he, zero_sub, abs_neg, abs_of_nonneg ht0] at hi

lemma inverse_error (B : Region X) {ρ d R ε : ℝ}
    (hd : 0 ≤ d) (ht : 0 ≤ t)
    (ha : ‖a - (b - x)‖ ≤ B.K * (2 * ‖b - x‖) * t)
    (he : ‖b - x - z‖ ≤ ε * d) (hz : ‖z‖ ≤ R * d)
    (hK : B.K * (2 * (ε + R)) * t + ε ≤ ρ) :
    ‖a - z‖ ≤ ρ * d := by
  have hbx : ‖b - x‖ ≤ (ε + R) * d := by
    rw [add_mul]
    exact (norm_le_norm_sub_add _ z).trans (add_le_add he hz)
  refine (norm_sub_le_norm_sub_add_norm_sub a (b - x) z).trans ?_
  refine (add_le_add ha he).trans ?_
  calc
    _ ≤ B.K * (2 * ((ε + R) * d)) * t + ε * d :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hbx (by norm_num)) B.Kpos.le) ht) le_rfl
    _ = (B.K * (2 * (ε + R)) * t + ε) * d := by ring
    _ ≤ ρ * d := mul_le_mul_of_nonneg_right hK hd

/-- Prepending a one-sided covering ball before a fixed control produces a
centered ball. No equality of reachable sets with their closures is needed. -/
theorem shift_ball (B : Region X) (hX : X.drift 0 = 0)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t < B.horizon) (hx : x ∈ X.reachable t)
    {ρ d R : ℝ} (_hρ : 0 < ρ) (hd : 0 < d)
    (hcov : ball z (ρ*d) ⊆ X.reachable s) (hz : ‖z‖ ≤ R*d)
    (hnear : ‖x + z‖ ≤ ρ/4*d) (hsmall : ρ/4*d + B.M*t ≤ B.r)
    (hk : B.K * (2 * (ρ/2 + R)) * t < ρ/2) :
    ball (0 : State) (ρ/4*d) ⊆ X.reachable (s+t) := by
  intro b hb
  rw [mem_ball, dist_zero_right] at hb
  obtain ⟨w, q, hq, he, hqB, hi⟩ := inverse_step B hX
    ((le_add_of_nonneg_left hs).trans_lt hst) hx (b := b) (by linarith)
  have he' : ‖b - x - z‖ ≤ ρ/2*d := by
    rw [sub_sub]
    linarith [norm_sub_le b (x + z)]
  have hpre : q 0 ∈ ball z (ρ*d) := by
    rw [mem_ball, dist_eq_norm]
    exact (inverse_error B hd.le ht hi he' hz le_rfl).trans_lt
      (mul_lt_mul_of_pos_right (by linarith) hd)
  rw [← he]
  exact follow B ht hst (hcov hpre) (w.admissible _) hq hqB

/-- A version of countable concatenation that selects its intermediate points
recursively from sets whose radii tend to zero. -/
theorem chain_cover (B : Region X) {t : ℕ → ℝ} {P : ℕ → Set State}
    (ht : Antitone t) (hp : ∀ n, 0 ≤ t n) (ht0 : Tendsto t atTop (𝓝 0))
    (hvanish : ∀ y : ℕ → State, (∀ i, y i ∈ P i) → Tendsto y atTop (𝓝 0))
    (hsmall : ∀ z ∈ P 0, ‖z‖ + B.M * t 0 ≤ B.r) (hk : B.K * t 0 ≤ 1 / 2)
    (step : ∀ n, ∀ z ∈ P n, ∃ (u : Signal m) (q : ℝ → State),
      X.Solves u.val (q 0) (t n - t (n+1)) q ∧ q (t n - t (n+1)) = z ∧
      (∀ r ∈ Icc 0 (t n - t (n+1)), ‖q r‖ ≤ B.r) ∧ q 0 ∈ P (n+1)) :
    P 0 ⊆ X.reachable (t 0) := by
  intro z hz
  have hnext (n) (a : P n) : ∃ (b : P (n+1)) (u : Signal m) (q : ℝ → State),
      X.Solves u.val b.val (t n - t (n+1)) q ∧ q (t n - t (n+1)) = a.val ∧
      ∀ r ∈ Icc 0 (t n - t (n+1)), ‖q r‖ ≤ B.r := by
    obtain ⟨u, q, hq, he, hb, h⟩ := step n a a.property
    exact ⟨⟨q 0, h⟩, u, q, hq, he, hb⟩
  choose nextPt hw using hnext
  let p : ∀ n, P n := Nat.rec (motive := fun n => ↥(P n)) ⟨z, hz⟩ nextPt
  exact backward_chain B (x := fun i => (p i).val) ht hp ht0
    (hvanish _ (fun i => (p i).property)) (hsmall z hz) hk (fun n => hw n (p n))

end System
end STLC3
