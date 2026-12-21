/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UniformRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From a full cone to all sufficiently small reachable balls -/

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace System
variable {m : ℕ} {X : System m}

theorem PowerBall.direction (h : X.PowerBall) (v : State) : X.Direction v := by
  obtain ⟨k, _, c, hc, hb⟩ := powerBall_iff_nat.mp h
  refine direction_of_leading (k := k+1) (Nat.succ_pos k) (C := 1) one_pos ?_
  intro ε hε
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), t * ‖v‖ < c :=
    ((show ContinuousAt (fun t : ℝ => t * ‖v‖) 0 by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds).eventually_lt_const (by simpa using hc)
  filter_upwards [hb, hsmall, self_mem_nhdsWithin] with t ht hv ht'
  change 0 < t at ht'
  rw [one_mul]
  refine ⟨_, ht (show t^(k+1) • v ∈ ball (0 : State) (c*t^k) from ?_), by simp; positivity⟩
  rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (pow_pos ht' _).le,
      pow_succ, mul_assoc, mul_comm c]
  exact mul_lt_mul_of_pos_left hv (pow_pos ht' _)

theorem powerBall_of_full (hX : X.drift 0 = 0) (h : ∀ v, X.Direction v) : X.PowerBall := by
  obtain ⟨k, hk, hv⟩ := rate_full h
  let B := X.region
  let ε : ℝ := (1/2)^k / 4
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε ≤ 1 := by
    unfold ε
    linarith [pow_le_one₀ (n := k) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  have hopen := uniform_rate (isCompact_closedBall (0 : State) 1) (fun v _ => hv v) hε
  have hrad : ∀ᶠ d in 𝓝[>] (0:ℝ), d^k + B.M * d < B.r :=
    ((show ContinuousAt (fun t : ℝ => t^k + B.M * t) 0 by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds).eventually_lt_const (by simpa [zero_pow hk.ne'] using B.rpos)
  have hstep : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ b : State, ‖b‖ < 1 * d^k →
      ∃ (a : State) (w : Signal m) (q : ℝ → State),
        ‖a‖ < 1 * (d/2)^k ∧ X.Solves w.val a d q ∧ q d = b ∧
        ∀ r ∈ Icc 0 d, ‖q r‖ ≤ B.r := by
    filter_upwards [hopen, hrad, Ioo_mem_nhdsGT B.horizon_pos] with d ha hr hd
    intro b hb
    rw [one_mul] at hb
    have hdk := pow_pos hd.1 k
    have hmem : (d^k)⁻¹ • b ∈ closedBall (0 : State) 1 := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hdk).le,
          inv_mul_le_iff₀ hdk, mul_one]
      exact hb.le
    obtain ⟨x, hx, hxb⟩ := ha _ hmem _ hdk.le le_rfl
    rw [smul_inv_smul₀ hdk.ne'] at hxb
    have hreach := X.reachable_mono (mul_le_of_le_one_left hd.1.le hε') hx
    obtain ⟨w, p, hp, hep⟩ := exact_time B hX hd.2 hreach
    have hu := w.admissible d
    have hK := B.short_lip hd.2
    obtain ⟨q, hq, heq, hqB⟩ := B.solve_back hd.1.le hu
      (a := b) (by linarith) hK
    refine ⟨q 0, w, q, ?_, hq, heq, hqB⟩
    have hcomp := hq.compare hp B hu hK hqB
      (fun r hrt => (hp.stays B hu (B.zero_small hd.2) r hrt).le)
      (D := 0) le_rfl (by simp) (right_mem_Icc.mpr hd.1.le) (left_mem_Icc.mpr hd.1.le)
    rw [hp.initial, sub_zero, heq, hep, zero_mul, add_zero, norm_sub_rev b x] at hcomp
    have hpow : (d / 2)^k = (1/2:ℝ)^k * d^k := by rw [← mul_pow]; congr 1; ring
    rw [one_mul, hpow]
    refine hcomp.trans_lt ?_
    have hp' : 0 < (1/2:ℝ)^k * d^k := mul_pos (by positivity) hdk
    unfold ε at hxb
    linarith
  have hfinal := powerBall_of_predecessors hk one_pos hstep
  refine powerBall_iff_nat.mpr ⟨k, hk, 1 / 2^k, by positivity, ?_⟩
  filter_upwards [hfinal] with T ht
  rwa [show (1:ℝ) / 2^k * T^k = 1 * (T/2)^k by rw [div_pow]; ring]

theorem powerBall_iff_full (hX : X.drift 0 = 0) :
    X.PowerBall ↔ ∀ v, X.Direction v :=
  ⟨PowerBall.direction, powerBall_of_full hX⟩

/-- The entire fully actuated branch of Theorem 1.2. -/
theorem initialSpace_top (hX : X.drift 0 = 0) (h : X.initialSpace = ⊤) :
    X.PowerBall ∧ X.JetPersistence := by
  have hb := powerBall_of_full hX (fun v => direction_of_mem_initialSpace hX (v := v) (by simp [h]))
  exact ⟨hb, hb.jetPersistence hX⟩

theorem STLC.initialSpace_ne_bot (hx : X.STLC) (hX : X.drift 0 = 0) :
    X.initialSpace ≠ ⊥ := by
  intro he
  have hi (i : Fin m) : X.input i 0 = 0 :=
    (Submodule.eq_bot_iff _).mp he _ (Submodule.subset_span ⟨i, rfl⟩)
  let B := X.region
  let T := B.horizon / 2
  have ht := half_lt_self B.horizon_pos
  have hsub : X.reachable T ⊆ {(0 : State)} := by
    rintro _ ⟨τ, hτ, hT, u, q, hu, hq, rfl⟩
    have hs : X.Solves u 0 τ (fun _ => 0) :=
      ⟨rfl, (still_solves hX τ).ac,
        Eventually.of_forall fun t => by simpa [velocity, hi, hX] using hasDerivAt_const t (0 : State)⟩
    exact B.unique hu (B.zero_small (hT.trans_lt ht)) (B.short_lip (hT.trans_lt ht)) hq hs
      (right_mem_Icc.mpr hτ)
  have ho := interior_mono hsub (stlc_iff_all.mp hx T (half_pos B.horizon_pos))
  rw [interior_singleton] at ho
  exact ho

end System
end STLC3
