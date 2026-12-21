/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Covering a patch in the interior of a cone of leading directions

At scale d the center is d • v. On the last half-interval aim short by
d' • v, where d' = (1/2)^k d. Then the exact predecessor lies in the smaller
ball, on the *same* side of the supporting plane. The construction works even
without a continuous choice of realizing controls.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace System

variable {m k : ℕ} {X : System m} {K : Set State} {R ρ σ ε T d : ℝ} {v b : State}

private lemma patch_norm_bound (hv : ‖v‖ ≤ R) (hd : 0 ≤ d)
    (hb : b ∈ closedBall (d • v) (ρ*d)) : ‖b‖ ≤ (ρ+R)*d := by
  rw [mem_closedBall, dist_eq_norm] at hb
  refine (norm_le_norm_sub_add b (d • v)).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hd, add_mul, mul_comm R]
  exact add_le_add hb (mul_le_mul_of_nonneg_left hv hd)

/-- Normalize the desired increment. The direction remains in the same
compact patch of the cone. -/
private lemma patch_direction (hρ : 0 < ρ) (hσ : 0 < σ) (hσ' : σ ≤ 1/2)
    (hd : 0 < d) (hb : b ∈ closedBall (d • v) (ρ*d)) :
    ∃ w ∈ closedBall v (2*ρ), (d - σ*d) • w = b - (σ*d) • v := by
  let a := d - σ*d
  have ha : 0 < a := sub_pos.mpr (mul_lt_of_lt_one_left hd (by linarith))
  refine ⟨a⁻¹ • (b - (σ*d) • v), ?_, smul_inv_smul₀ ha.ne' _⟩
  rw [mem_closedBall, dist_eq_norm] at hb ⊢
  have he : a⁻¹ • (b - (σ*d) • v) - v = a⁻¹ • (b - d • v) := by
    rw [← smul_right_inj ha.ne', smul_sub, smul_inv_smul₀ ha.ne', smul_inv_smul₀ ha.ne']
    dsimp [a]
    rw [sub_smul]
    abel
  rw [he, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le, inv_mul_le_iff₀ ha]
  refine hb.trans ?_
  have h : d ≤ 2 * a := by unfold a; nlinarith
  nlinarith

lemma patch_predecessor (B : Region X) (hX : X.drift 0 = 0)
    (hρ : 0 < ρ) (hσ : 0 < σ) (hσ' : σ ≤ 1/2)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) (hT : 0 < T) (ht : T < B.horizon)
    (hd : 0 < d) (hd' : d ≤ T^k) (hv : ‖v‖ ≤ R) (hK : closedBall v (2*ρ) ⊆ K)
    (happrox : ∀ w ∈ K, ∀ a : ℝ, 0 ≤ a → a ≤ T^k →
      ∃ x ∈ X.reachable (ε*T), ‖x - a • w‖ ≤ ε*a)
    (hsize : (ρ+R)*d + B.M*T ≤ B.r)
    (hsmall : B.K * (2 * (ε + R)) * (T/2) + ε ≤ ρ*σ)
    (hb : b ∈ closedBall (d • v) (ρ*d)) :
    ∃ (u : Signal m) (q : ℝ → State), X.Solves u.val (q 0) (T/2) q ∧ q (T/2) = b ∧
      (∀ r ∈ Icc 0 (T/2), ‖q r‖ ≤ B.r) ∧ q 0 ∈ closedBall ((σ*d) • v) (ρ*(σ*d)) := by
  obtain ⟨w, hw, he⟩ := patch_direction hρ hσ hσ' hd hb
  have hd₁ : σ*d ≤ d := mul_le_of_le_one_left hd.le (by linarith)
  have hd₂ := sub_le_self d (mul_pos hσ hd).le
  obtain ⟨x, hx, hxe⟩ := happrox w (hK hw) _ (sub_nonneg.mpr hd₁) (hd₂.trans hd')
  have hcost : ε*T ≤ T/2 := by linarith [mul_le_mul_of_nonneg_right hε' hT.le]
  have hnb := patch_norm_bound hv hd.le hb
  have hMT := mul_le_mul_of_nonneg_left (half_lt_self hT).le B.Mpos.le
  obtain ⟨u, q, hq, hqb, hqB, hi⟩ := inverse_step B hX
    ((half_lt_self hT).trans ht) (X.reachable_mono hcost hx) (b := b) (by linarith)
  refine ⟨u, q, hq, hqb, hqB, ?_⟩
  have hdiff : ‖b - x - (σ*d) • v‖ ≤ ε*d := by
    rw [sub_right_comm, norm_sub_rev, ← he]
    exact hxe.trans (mul_le_mul_of_nonneg_left hd₂ hε.le)
  have hz : ‖(σ*d) • v‖ ≤ R*d := by
    rw [norm_smul, Real.norm_of_nonneg (mul_pos hσ hd).le, mul_comm R]
    exact mul_le_mul hd₁ hv (norm_nonneg _) hd.le
  rw [mem_closedBall, dist_eq_norm, ← mul_assoc]
  exact inverse_error B hd.le (half_pos hT).le hi hdiff hz hsmall


/-- Uniform one-sided coverage at all scales d ≤ T^k, for all centers whose
doubled relative neighborhood stays inside the compact set of directions K. -/
theorem patch_cover (hX : X.drift 0 = 0) (hk : 0 < k) (hK : IsCompact K)
    (hrate : ∀ w ∈ K, X.AtRate k w) (hR : 0 ≤ R) (hρ : 0 < ρ) :
    ∀ᶠ T in 𝓝[>] (0 : ℝ), ∀ v : State, ‖v‖ ≤ R → closedBall v (2*ρ) ⊆ K →
      ∀ d : ℝ, 0 < d → d ≤ T^k → closedBall (d • v) (ρ*d) ⊆ X.reachable T := by
  let B := X.region
  let σ : ℝ := (1/2)^k
  let ε := min (1/2) (ρ*σ/2)
  have hσ : 0 < σ := pow_pos (by norm_num) _
  have hσ' : σ ≤ 1/2 := pow_le_of_le_one (by norm_num) (by norm_num) hk.ne'
  have hε : 0 < ε := lt_min (by norm_num) (half_pos (mul_pos hρ hσ))
  have hε' : ε ≤ 1/2 := min_le_left _ _
  have hε'' : ε < ρ*σ := (min_le_right _ _).trans_lt (half_lt_self (mul_pos hρ hσ))
  have hsize : ∀ᶠ t in 𝓝[>] (0 : ℝ), (ρ+R)*t^k + B.M*t ≤ B.r :=
    ((show ContinuousAt (fun t : ℝ => (ρ+R)*t^k + B.M*t) 0 by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds).eventually_le_const (by simpa [zero_pow hk.ne'] using B.rpos)
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), B.K * (2 * (ε + R)) * (t/2) + ε ≤ ρ*σ :=
    ((show ContinuousAt (fun t : ℝ => B.K * (2 * (ε + R)) * (t/2) + ε) 0 by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds).eventually_le_const (by simpa using hε'')
  obtain ⟨δ, hδ, hall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((uniform_rate hK hrate hε).and (hsize.and (hsmall.and (Ioo_mem_nhdsGT B.horizon_pos))))
  filter_upwards [Ioo_mem_nhdsGT hδ] with T ht
  intro v hv hsub d hd hd'
  let t : ℕ → ℝ := fun n => (1/2)^n * T
  let r : ℕ → ℝ := fun n => σ^n * d
  let P := fun n => closedBall (r n • v) (ρ * r n)
  have ht0 : t 0 = T := by simp [t]
  have hr0 : r 0 = d := by simp [r]
  have hpos (n) : 0 < t n := mul_pos (by positivity) ht.1
  have hrpos (n) : 0 < r n := mul_pos (pow_pos hσ _) hd
  have hhalf (n) : t (n+1) = t n / 2 := by simp only [t, pow_succ]; ring
  have hnext (n) : r (n+1) = σ * r n := by simp only [r, pow_succ]; ring
  have hanti : Antitone t := antitone_nat_of_succ_le
    (fun n => by rw [hhalf]; exact (half_lt_self (hpos n)).le)
  have hmem (n) : t n ∈ Ioo 0 δ :=
    ⟨hpos n, (hanti (Nat.zero_le n)).trans_lt (by rw [ht0]; exact ht.2)⟩
  have hpow (n) : r n ≤ t n ^ k := by
    unfold r t σ
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k n]
    exact mul_le_mul_of_nonneg_left hd' (by positivity)
  have hbound (n) : (ρ+R)*r n + B.M*t n ≤ B.r :=
    (add_le_add (mul_le_mul_of_nonneg_left (hpow n) (by positivity)) le_rfl).trans
      (hall (hmem n)).2.1
  have htend : Tendsto t atTop (𝓝 0) := by
    simpa only [zero_mul, t] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_const T
  have hrtend : Tendsto r atTop (𝓝 0) := by
    simpa only [zero_mul, r] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hσ.le (by linarith)).mul_const d
  have hgoal : P 0 ⊆ X.reachable (t 0) := by
    apply chain_cover B hanti (fun n => (hpos n).le) htend
    · intro y hy
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun n => patch_norm_bound hv (hrpos n).le (hy n)) ?_
      simpa using hrtend.const_mul (ρ+R)
    · intro z hz
      exact (add_le_add (patch_norm_bound hv (hrpos 0).le hz) le_rfl).trans (hbound 0)
    · exact B.short_lip (hall (hmem 0)).2.2.2.2
    · intro n z hz
      obtain ⟨happ, _, hs, ht'⟩ := hall (hmem n)
      have hlen : t n - t (n+1) = t n / 2 := by rw [hhalf]; ring
      rw [hlen]
      change ∃ _ _, _ ∧ _ ∧ _ ∧ _ ∈ closedBall (r (n+1) • v) (ρ * r (n+1))
      rw [hnext]
      exact patch_predecessor B hX hρ hσ hσ' hε hε' (hpos n) ht'.2
        (hrpos n) (hpow n) hv hsub happ (hbound n) hs hz
  simpa only [P, ht0, hr0] using hgoal


/-- Uniformity in the center is needed for increments with bounded but
unprescribed horizontal slope. -/
theorem halfspace_cover (hX : X.drift 0 = 0)
    (L : State →L[ℝ] ℝ) (e : State) (he : L e = 1)
    (h : ∀ x, L x = 0 → X.Direction x) (hv : X.Direction e) :
    ∃ k : ℕ, 0 < k ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ R : ℝ, 0 ≤ R →
      ∀ᶠ T in 𝓝[>] (0 : ℝ), ∀ v : State, ‖v‖ ≤ R → L v = 1 →
        ∀ d : ℝ, 0 < d → d ≤ T^k → closedBall (d • v) (ρ*d) ⊆ X.reachable T := by
  obtain ⟨k, hk, hk'⟩ := rate_halfspace (X := X) L.toLinearMap e he h hv
  let ρ := 1 / (4 * (1 + ‖L‖))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hr : ‖L‖ * (2 * ρ) ≤ 1 := by
    have h₁ : ρ * (4 * (1 + ‖L‖)) = 1 := div_mul_cancel₀ _ (by positivity)
    nlinarith
  refine ⟨k, hk, ρ, hρ, ?_⟩
  intro R hR
  let K := closedBall (0 : State) (R + 2 * ρ) ∩ {w | 0 ≤ L w}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const L.continuous)
  filter_upwards [patch_cover hX hk hK (fun w hw => hk' w hw.2) hR hρ] with T ht
  intro v hv' hLv
  apply ht v hv'
  intro w hw
  rw [mem_closedBall, dist_eq_norm] at hw
  constructor
  · rw [mem_closedBall, dist_zero_right]
    exact (norm_le_norm_sub_add w v).trans (by linarith)
  · have hb := (L.le_opNorm (w-v)).trans
      ((mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans hr)
    rw [map_sub, hLv, Real.norm_eq_abs, abs_le] at hb
    change 0 ≤ L w
    linarith

end System
end STLC3
