/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Delete
public import STLC3.Patch
public import STLC3.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open Asymptotics

namespace System

variable {m : ℕ} {X : System m} {L : State →L[ℝ] ℝ} {e : State}

/-- Uniform version of the return argument in §4. The exponent and allowed
relative error are independent of the slope bound. -/
theorem compensated_ball (hX : X.drift 0 = 0) (he : L e = 1)
    (h : ∀ x, L x = 0 → X.Direction x) (hv : X.Direction e) :
    ∃ k : ℕ, 0 < k ∧ ∃ η : ℝ, 0 < η ∧ ∀ R : ℝ, 0 ≤ R →
      ∀ᶠ T in 𝓝[>] (0 : ℝ), ∀ τ d ε : ℝ, τ ≤ T/2 → 0 < d → d ≤ T^k → ε ≤ η*d →
        X.Compensated L R τ d ε → ball (0 : State) (η*d) ⊆ X.reachable T := by
  obtain ⟨k, _, ρ, hρ, hcov⟩ := halfspace_cover hX L e he h hv
  let η := min 1 (ρ/8)
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη' : η ≤ ρ/8 := min_le_right _ _
  let B := X.region
  refine ⟨k+1, Nat.succ_pos _, η, hη, ?_⟩
  intro R hR
  obtain ⟨δ, hδ, hall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hcov R hR)
  have hdel : ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 * ((R+1)*t^(k+1)) ≤ B.r / 2 :=
    ((show ContinuousAt (fun t : ℝ => 2 * ((R+1)*t^(k+1))) 0 by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds).eventually_le_const (by simpa using half_pos B.rpos)
  have hlim : ∀ᶠ t in 𝓝[>] (0 : ℝ), B.K * (2 * (R+1)) * (t/2) ≤ ρ/8 :=
    ((show ContinuousAt (fun t : ℝ => B.K * (2 * (R+1)) * (t/2)) 0 by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds).eventually_le_const (by simpa using (show 0 < ρ/8 by positivity))
  have hsize : ∀ᶠ t in 𝓝[>] (0 : ℝ), ρ/4*t^(k+1) + B.M*(t/2) ≤ B.r :=
    ((show ContinuousAt (fun t : ℝ => ρ/4*t^(k+1) + B.M*(t/2)) 0 by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds).eventually_le_const (by simpa using B.rpos)
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), B.K * (2 * (ρ/2 + R)) * (t/2) < ρ/2 :=
    ((show ContinuousAt (fun t : ℝ => B.K * (2 * (ρ/2 + R)) * (t/2)) 0 by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa using half_pos hρ))
  filter_upwards [hdel, hlim, hsize, hsmall, Ioo_mem_nhdsGT hδ,
    Ioo_mem_nhdsGT B.horizon_pos, Ioo_mem_nhdsGT (pow_pos (show (0:ℝ)<1/2 by norm_num) k)]
    with T hdelT hlimT hsizeT hsmallT hT ht ht'
  intro τ d ε hτ hd hd' hε hc
  have hht := half_lt_self hT.1
  have h₁ : ε ≤ d := hε.trans (mul_le_of_le_one_left hd.le (min_le_left _ _))
  have h₂ : 2 * ((R+1)*d) ≤ B.r / 2 := by
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd' (by positivity))
      (by norm_num)) hdelT
  obtain ⟨x, w, hx, hw, hw', hxe⟩ := hc.erase B hR hd h₁ (by linarith [ht.2]) h₂
  have hnear : ‖x+w‖ ≤ ρ/4*d := by
    have hK := B.Kpos
    have hle := (mul_le_mul_of_nonneg_left hτ (show 0 ≤ B.K * (2*(R+1)) by positivity)).trans hlimT
    linarith [mul_le_mul_of_nonneg_right hle hd.le, mul_le_mul_of_nonneg_right hη' hd.le]
  have hv' : ‖d⁻¹ • w‖ ≤ R := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hd).le, inv_mul_le_iff₀ hd, mul_comm d]
    exact hw'
  have hl : L (d⁻¹ • w) = 1 := by rw [map_smul, hw, smul_eq_mul, inv_mul_cancel₀ hd.ne']
  have hd'' : d ≤ (T/2)^k := by
    rw [div_eq_mul_one_div, mul_pow]
    rw [pow_succ] at hd'
    exact hd'.trans (mul_le_mul_of_nonneg_left ht'.2.le (pow_nonneg hT.1.le _))
  have hco := hall (show T/2 ∈ Ioo 0 δ from ⟨half_pos hT.1, hht.trans hT.2⟩)
    _ hv' hl d hd hd''
  rw [smul_inv_smul₀ hd.ne'] at hco
  have hs := shift_ball B hX (half_pos hT.1).le (half_pos hT.1).le
    (by rw [add_halves]; exact ht.2) (X.reachable_mono hτ hx) hρ hd
    (ball_subset_closedBall.trans hco) hw' hnear
    ((add_le_add (mul_le_mul_of_nonneg_left hd' (by positivity)) le_rfl).trans hsizeT) hsmallT
  rw [add_halves] at hs
  exact (ball_subset_ball (mul_le_mul_of_nonneg_right (by linarith) hd.le)).trans hs


namespace BadTimes

variable (b : BadTimes X) (hX : X.drift 0 = 0) (he : L e = 1)
    (h : ∀ x, L x = 0 → X.Direction x) (hv : X.Direction e)
include hX he h hv

/-- Direct mass estimate, without passing to a further subsequence. -/
theorem mass_bound (R : ℝ) (hR : 0 ≤ R) :
    ∃ k : ℕ, 0 < k ∧ ∃ η : ℝ, 0 < η ∧
      ∀ᶠ n in atTop, ∀ τ d ε : ℝ, τ ≤ b.t n / 2 → d ≤ b.t n ^ k →
        X.Compensated L R τ d ε → η*d ≤ max ε (b.t n ^ n) := by
  obtain ⟨k, hk, η, hη, hball⟩ := compensated_ball hX he h hv
  refine ⟨k, hk, η, hη, ?_⟩
  filter_upwards [b.tendsto_right.eventually (hball R hR)] with n hn
  intro τ d ε hτ hd hc
  by_contra! hfail
  obtain ⟨hε, hmiss⟩ := max_lt_iff.mp hfail
  have hd' : 0 < d :=
    pos_of_mul_pos_right ((pow_pos (b.pos n) n).trans hmiss) hη.le
  exact b.miss n ((ball_subset_ball hmiss.le).trans (hn τ d ε hτ hd' hd hε.le hc))

variable {σ : ℕ → ℕ} {τ d ε : ℕ → ℝ} {R a a' : ℝ}

/-- The estimates are uniform over arbitrary choices at the selected scales. -/
theorem mass_bound_seq (hσ : Tendsto σ atTop atTop) (hR : 0 ≤ R)
    (ha : 0 < a) (ha' : 0 < a')
    (hτ : τ =O[atTop] (fun n => b.scale (σ n) ^ a))
    (hd : d =O[atTop] (fun n => b.scale (σ n) ^ a')) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, ∀ δ : ℝ,
      X.Compensated L R (τ n) (d n) δ → η * d n ≤ max δ (b.t (σ n) ^ (σ n)) := by
  obtain ⟨k, _, η, hη, hbound⟩ := b.mass_bound hX he h hv R hR
  have ht := hτ.trans_isLittleO ((b.scale_vs_time ha 1).comp_tendsto hσ)
  have hdt := hd.trans_isLittleO ((b.scale_vs_time ha' k).comp_tendsto hσ)
  refine ⟨η, hη, ?_⟩
  filter_upwards [hσ.eventually hbound, ht.def (show (0:ℝ)<1/2 by norm_num), hdt.def one_pos]
    with n hn ht' hd'
  simp only [Function.comp_apply, pow_one, Real.norm_of_nonneg (b.pos (σ n)).le] at ht'
  simp only [Function.comp_apply, one_mul,
    Real.norm_of_nonneg (pow_pos (b.pos (σ n)) k).le] at hd'
  intro δ hc
  exact hn _ _ _ (by rw [Real.norm_eq_abs] at ht'; linarith [le_abs_self (τ n)]) ((le_abs_self _).trans hd') hc

/-- Lemma 4.2 for all subsequences, including jumps represented by bounded cumulative
increments. The duration and mass may have different positive upper exponents. -/
theorem prohibit (hσ : Tendsto σ atTop atTop) (hR : 0 ≤ R)
    (ha : 0 < a) (ha' : 0 < a')
    (hτ : τ =O[atTop] (fun n => b.scale (σ n) ^ a))
    (hd : d =O[atTop] (fun n => b.scale (σ n) ^ a')) {c : ℝ}
    (hlo : (fun n => b.scale (σ n) ^ c) =O[atTop] d)
    (herr : ε =o[atTop] d) :
    ∀ᶠ n in atTop, ¬ X.Compensated L R (τ n) (d n) (ε n) := by
  obtain ⟨η, hη, hbound⟩ := b.mass_bound_seq hX he h hv hσ hR ha ha' hτ hd
  have hmiss := ((b.miss_vs_scale c).comp_tendsto hσ).trans_isBigO hlo
  filter_upwards [hbound, hmiss.def (half_pos hη), herr.def (half_pos hη)] with n hn hm he'
  intro hc
  have hm' : 0 < b.t (σ n) ^ (σ n) := pow_pos (b.pos _) _
  simp only [Function.comp_apply, Real.norm_of_nonneg hm'.le,
    Real.norm_of_nonneg hc.2.1] at hm
  rw [Real.norm_of_nonneg hc.2.1, Real.norm_of_nonneg hc.2.2.1] at he'
  have hi := (hn _ hc).trans (max_le he' hm)
  linarith

/-- Consequence just after Lemma 4.2. -/
theorem mass_of_error (hσ : Tendsto σ atTop atTop) (hR : 0 ≤ R)
    (ha : 0 < a) (ha' : 0 < a')
    (hτ : τ =O[atTop] (fun n => b.scale (σ n) ^ a))
    (hd : d =O[atTop] (fun n => b.scale (σ n) ^ a')) {c : ℝ}
    (herr : ε =O[atTop] (fun n => b.scale (σ n) ^ c))
    (hc : ∀ᶠ n in atTop, X.Compensated L R (τ n) (d n) (ε n)) :
    d =O[atTop] (fun n => b.scale (σ n) ^ c) := by
  obtain ⟨η, hη, hbound⟩ := b.mass_bound_seq hX he h hv hσ hR ha ha' hτ hd
  obtain ⟨C, hC⟩ := isBigO_iff.mp herr
  have hmiss := ((b.miss_vs_scale c).comp_tendsto hσ).def one_pos
  refine IsBigO.of_bound (η⁻¹ * max C 1) ?_
  filter_upwards [hbound, hc, hC, hmiss] with n hn hc' he' hm
  simp only [Function.comp_apply] at hm
  rw [Real.norm_of_nonneg hc'.2.1, mul_assoc, le_inv_mul_iff₀ hη]
  refine (hn _ hc').trans (max_le ?_ ?_)
  · exact ((le_abs_self _).trans he').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact ((le_abs_self _).trans hm).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end BadTimes
end System
end STLC3
