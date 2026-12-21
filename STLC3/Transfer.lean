/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Jets
public import STLC3.BackwardChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From a centered reachable ball to persistence, with no auxiliary cone hypothesis

Start with the last half of the time budget. An X-control reaches the target.
Solve the same control for Y with that terminal value. The initial discrepancy
is of order d^(n+2) on a time interval of length d. Correct it on the preceding
half-scale, and repeat. The switches accumulate only at time zero.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace System

variable {m n : ℕ} {X Y : System m} {c : ℝ}

private lemma right_limit {f : ℝ → ℝ} (hf : ContinuousAt f 0) {z : ℝ} (hz : f 0 < z) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < z :=
  (hf.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const hz

/-- For each target, the next smaller ball contains a predecessor for Y.
All estimates are uniform in the chosen target and in the X-control. -/
theorem SameJet.predecessor (h : X.SameJet Y n) (hX : X.drift 0 = 0)
    (hn : 0 < n) (hc : 0 < c)
    (hball : ∀ᶠ d in 𝓝[>] (0 : ℝ), ball (0 : State) (c * d^n) ⊆ X.reachable d) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ b : State, ‖b‖ < c * d^n →
      ∃ (a : State) (w : Signal m) (q : ℝ → State),
        ‖a‖ < c * (d / 2)^n ∧ Y.Solves w.val a d q ∧ q d = b ∧
        ∀ r ∈ Icc 0 d, ‖q r‖ ≤ Y.region.r := by
  let A := X.region
  let B := Y.region
  obtain ⟨C, ρ, hC, hρ, hvel⟩ := h.velocity_bound
  have hrad : ∀ᶠ d in 𝓝[>] (0 : ℝ), c * d^n + B.M * d < B.r :=
    right_limit (f := fun d => c * d^n + B.M * d) (by fun_prop)
      (by simpa [zero_pow hn.ne'] using B.rpos)
  have hs : ∀ᶠ d in 𝓝[>] (0 : ℝ), A.M * d < min A.r (min B.r ρ) :=
    right_limit (f := fun d => A.M * d) (by fun_prop)
      (by simpa using lt_min A.rpos (lt_min B.rpos hρ))
  have hgain : ∀ᶠ d in 𝓝[>] (0 : ℝ), 2 * C * A.M^(n+1) * d^2 < c / 2^n :=
    right_limit (f := fun d => 2 * C * A.M^(n+1) * d^2) (by fun_prop)
      (by simpa using div_pos hc (show 0 < (2:ℝ)^n by positivity))
  filter_upwards [hball, hrad, hs, hgain, Ioo_mem_nhdsGT A.horizon_pos,
    Ioo_mem_nhdsGT B.horizon_pos] with d hb hr hsmall hg hd hd'
  intro b hbt
  obtain ⟨w, p, hp, hep⟩ := exact_time A hX hd.2
    (hb (show b ∈ ball (0 : State) (c * d^n) by simpa using hbt))
  have hu := w.admissible d
  have hK := B.short_lip hd'.2
  obtain ⟨q, hq, heq, hqB⟩ := B.solve_back hd.1.le hu
    (a := b) (by linarith) hK
  refine ⟨q 0, w, q, ?_, hq, heq, hqB⟩
  obtain ⟨ha, hm⟩ := lt_min_iff.mp hsmall
  obtain ⟨hb', hρ'⟩ := lt_min_iff.mp hm
  have hpb (z) (hz : z ∈ Icc 0 d) : ‖p z‖ ≤ A.M * d :=
    (hp.from_zero A hu ha hz).trans (mul_le_mul_of_nonneg_left hz.2 A.Mpos.le)
  have hD : 0 ≤ C * (A.M * d)^(n+1) :=
    mul_nonneg hC.le (pow_nonneg (mul_nonneg A.Mpos.le hd.1.le) _)
  have hcomp := hq.compare hp B hu hK hqB (fun z hz => (hpb z hz).trans hb'.le) hD
    (fun z hz => (hvel _ ((hpb z hz).trans hρ'.le) _ (w.cube z)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hpb z hz) _) hC.le))
    (right_mem_Icc.mpr hd.1.le) (left_mem_Icc.mpr hd.1.le)
  rw [hp.initial, sub_zero, heq, hep, sub_self, norm_zero, zero_add] at hcomp
  refine hcomp.trans_lt ?_
  calc
    _ = (2 * C * A.M^(n+1) * d^2) * d^n := by rw [mul_pow, pow_succ d]; ring
    _ < c / 2^n * d^n := mul_lt_mul_of_pos_right hg (pow_pos hd.1 _)
    _ = _ := by rw [div_pow]; ring


/-- A dyadic induction with a genuine limiting endpoint. -/
theorem powerBall_of_predecessors (hn : 0 < n) (_hc : 0 < c)
    (hstep : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ b : State, ‖b‖ < c * d^n →
      ∃ (a : State) (w : Signal m) (q : ℝ → State),
        ‖a‖ < c * (d / 2)^n ∧ Y.Solves w.val a d q ∧ q d = b ∧
        ∀ r ∈ Icc 0 d, ‖q r‖ ≤ Y.region.r) :
    ∀ᶠ T in 𝓝[>] (0 : ℝ), ball (0 : State) (c * (T/2)^n) ⊆ Y.reachable T := by
  let B := Y.region
  obtain ⟨δ, hδ, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hstep
  have hrad : ∀ᶠ T in 𝓝[>] (0 : ℝ), c * (T / 2)^n + B.M * T < B.r :=
    right_limit (f := fun T => c * (T / 2)^n + B.M * T) (by fun_prop)
      (by simpa [zero_pow hn.ne'] using B.rpos)
  filter_upwards [hrad, Ioo_mem_nhdsGT B.horizon_pos, Ioo_mem_nhdsGT hδ] with T hr hT hδ'
  intro b hb
  rw [mem_ball, dist_zero_right] at hb
  let t : ℕ → ℝ := fun k => T * (1/2)^k
  have ht : t 0 = T := by simp [t]
  have hpos (k) : 0 < t k := mul_pos hT.1 (pow_pos (by norm_num) _)
  have hhalf (k) : t (k+1) = t k / 2 := by simp only [t, pow_succ]; ring
  have hlen (k) : t k - t (k+1) = t k / 2 := by rw [hhalf]; ring
  have hanti : Antitone t := antitone_nat_of_succ_le
    (fun k => by rw [hhalf]; exact (half_lt_self (hpos k)).le)
  have htend : Tendsto t atTop (𝓝 0) := by
    simpa only [mul_zero, t] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).const_mul T
  let P (k : ℕ) := {a : State // ‖a‖ < c * (t k / 2)^n}
  have hnext (k : ℕ) (x : P k) : ∃ (y : P (k+1)) (w : Signal m) (p : ℝ → State),
      Y.Solves w.val y.val (t k - t (k+1)) p ∧ p (t k - t (k+1)) = x.val ∧
      ∀ r ∈ Icc 0 (t k - t (k+1)), ‖p r‖ ≤ B.r := by
    have hlt : t k / 2 < δ := (half_lt_self (hpos k)).trans
      ((hanti (Nat.zero_le k)).trans_lt (ht ▸ hδ'.2))
    obtain ⟨a, w, q, ha, hq, he, hqB⟩ :=
      hs (show t k / 2 ∈ Ioo 0 δ from ⟨half_pos (hpos k), hlt⟩) x.val x.property
    rw [hlen]
    exact ⟨⟨a, by rwa [hhalf]⟩, w, q, hq, he, hqB⟩
  choose nextPt hpath using hnext
  let z : ∀ k, P k := Nat.rec (motive := P) ⟨b, by rwa [ht]⟩ nextPt
  let x : ℕ → State := fun k => (z k).val
  have hx : x 0 = b := rfl
  have hx0 : Tendsto x atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => (z k).property.le) ?_
    simpa [zero_pow hn.ne'] using ((htend.div_const 2).pow n).const_mul c
  rw [← hx, ← ht]
  apply backward_chain B hanti (fun k => (hpos k).le) htend hx0
  · rw [hx, ht]; linarith
  · rw [ht]; exact B.short_lip hT.2
  · exact fun k => hpath k (z k)

/-- A single order works for every Y. The time threshold comes after Y.
This also transfers the ball estimate, with the same integer exponent. -/
theorem PowerBall.transfer (h : X.PowerBall) (hX : X.drift 0 = 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : ℝ, 0 < c ∧ ∀ Y : System m, X.SameJet Y n →
      ∀ᶠ T in 𝓝[>] (0 : ℝ), ball (0 : State) (c * T^n) ⊆ Y.reachable T := by
  obtain ⟨k, hk, a, ha, hb⟩ := powerBall_iff_nat.mp h
  refine ⟨k, hk, a / 2^k, by positivity, ?_⟩
  intro Y hj
  filter_upwards [powerBall_of_predecessors hk ha (hj.predecessor hX hk ha hb)] with T ht
  rwa [show a / 2^k * T^k = a * (T/2)^k by rw [div_pow]; ring]

/-- The implication in §2.3, without a choice of leading coordinates. -/
theorem PowerBall.jetPersistence (h : X.PowerBall) (hX : X.drift 0 = 0) : X.JetPersistence := by
  obtain ⟨k, hk, a, ha, hb⟩ := h.transfer hX
  exact ⟨k, hk, fun Y hj => (powerBall_iff_nat.mpr ⟨k, hk, a, ha, hb Y hj⟩).stlc⟩

end System
end STLC3
