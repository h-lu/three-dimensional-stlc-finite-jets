/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FullCone
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bad times and the two independent scale comparisons of §4 -/

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

open Asymptotics
namespace System

variable {m : ℕ} {X : System m}

theorem not_powerBall_iff_misses :
    ¬X.PowerBall ↔ ∀ n : ℕ, ∀ δ > (0:ℝ), ∃ T ∈ Ioo 0 δ,
      ¬ball (0 : State) (T^n) ⊆ X.reachable T := by
  constructor
  · intro hn n δ hδ
    by_contra! h
    apply hn
    refine ⟨1, ↑(n+1), min δ 1, one_pos, by positivity, lt_min hδ one_pos, ?_⟩
    intro t ht ht'
    obtain ⟨hd, h1⟩ := lt_min_iff.mp ht'
    rw [one_mul, Real.rpow_natCast]
    exact (ball_subset_ball (pow_le_pow_of_le_one ht.le h1.le (Nat.le_succ n))).trans
      (h t ⟨ht, hd⟩)
  · intro h hb
    obtain ⟨n, _, c, hc, he⟩ := powerBall_iff_nat.mp hb
    obtain ⟨r, hr, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
    obtain ⟨T, hT, hmiss⟩ := h (n+1) (min c r) (lt_min hc hr)
    obtain ⟨ht, hr'⟩ := lt_min_iff.mp hT.2
    apply hmiss
    apply Subset.trans _ (show ball (0 : State) (c*T^n) ⊆ X.reachable T from hsub ⟨hT.1, hr'⟩)
    apply ball_subset_ball
    rw [pow_succ, mul_comm c]
    exact mul_le_mul_of_nonneg_left ht.le (pow_nonneg hT.1.le _)

/-- Equation (4.1). An explicit missed point is recorded for every index. -/
structure BadTimes (X : System m) where
  t : ℕ → ℝ
  pos : ∀ n, 0 < t n
  small : ∀ n, t n < 1
  decreasing : StrictAnti t
  limit : Tendsto t atTop (𝓝 0)
  miss : ∀ n, ¬ball (0 : State) (t n ^ n) ⊆ X.reachable (t n)

theorem badTimes_of_failure (h : ¬X.PowerBall) : Nonempty (BadTimes X) := by
  have hm := not_powerBall_iff_misses.mp h
  let P (n : ℕ) := {r : ℝ // 0 < r ∧ r < (1/2:ℝ)^n ∧
    ¬ball (0 : State) (r^n) ⊆ X.reachable r}
  have step (n) (x : P n) : ∃ y : P (n+1), y.val < x.val := by
    obtain ⟨y, hy, hy'⟩ := hm (n+1) (min x.val ((1/2)^(n+1))) (lt_min x.property.1 (by positivity))
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hy.2
    exact ⟨⟨y, hy.1, h₂, hy'⟩, h₁⟩
  choose nextPt hstep using step
  obtain ⟨s, hs, hs'⟩ := hm 0 1 one_pos
  let p : ∀ n, P n := Nat.rec (motive := P) ⟨s, hs.1, by simpa using hs.2, hs'⟩ nextPt
  let t := fun n => (p n).val
  have hpos (n) : 0 < t n := (p n).property.1
  have hup (n) : t n < (1/2:ℝ)^n := (p n).property.2.1
  refine ⟨⟨t, hpos, fun n => (hup n).trans_le (pow_le_one₀ (by norm_num) (by norm_num)),
    strictAnti_nat_of_succ_lt (fun n => hstep n (p n)), ?_, fun n => (p n).property.2.2⟩⟩
  exact squeeze_zero (fun n => (hpos n).le) (fun n => (hup n).le)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

namespace BadTimes
variable (b : BadTimes X)

def scale (n : ℕ) : ℝ := b.t n ^ Real.sqrt n
lemma scale_pos (n : ℕ) : 0 < b.scale n := Real.rpow_pos_of_pos (b.pos n) _

lemma tendsto_right : Tendsto b.t atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨b.limit, Eventually.of_forall b.pos⟩

/-- Every fixed positive power of the intermediate scale is small compared
with *every* fixed positive power of the budget. -/
theorem scale_vs_time {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (fun n => b.scale n ^ a) =o[atTop] (fun n => b.t n ^ k) := by
  rw [isLittleO_iff]
  intro c hc
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hs.eventually (eventually_ge_atTop (((k:ℝ)+1)/a)),
    b.limit.eventually_le_const hc] with n hn htc
  change ((k:ℝ)+1)/a ≤ Real.sqrt ↑n at hn
  rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (b.scale_pos n) a).le,
    Real.norm_of_nonneg (pow_pos (b.pos n) k).le, scale, ← Real.rpow_mul (b.pos n).le]
  calc
    _ ≤ b.t n ^ ((k:ℝ)+1) := Real.rpow_le_rpow_of_exponent_ge (b.pos n)
      (b.small n).le ((div_le_iff₀ ha).mp hn)
    _ = b.t n * b.t n ^ k := by rw [Real.rpow_add (b.pos n), Real.rpow_natCast,
      Real.rpow_one, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right htc (pow_pos (b.pos n) _).le

theorem miss_vs_scale (a : ℝ) :
    (fun n => b.t n ^ n) =o[atTop] (fun n => b.scale n ^ a) := by
  rw [isLittleO_iff]
  intro c hc
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hs.eventually (eventually_ge_atTop (max (a+1) 1)),
    b.limit.eventually_le_const hc] with n hn htc
  change max (a+1) 1 ≤ Real.sqrt ↑n at hn
  have h₁ := (max_le_iff.mp hn).1
  have h₂ := (max_le_iff.mp hn).2
  have hexp : Real.sqrt n * a + 1 ≤ (n:ℝ) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)]
  rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (b.scale_pos n) a).le,
    Real.norm_of_nonneg (pow_pos (b.pos n) n).le, scale, ← Real.rpow_mul (b.pos n).le,
    ← Real.rpow_natCast]
  calc
    _ ≤ b.t n ^ (Real.sqrt n * a + 1) :=
      Real.rpow_le_rpow_of_exponent_ge (b.pos n) (b.small n).le hexp
    _ = b.t n * b.t n ^ (Real.sqrt n * a) := by
      rw [Real.rpow_add (b.pos n), Real.rpow_one, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right htc (Real.rpow_pos_of_pos (b.pos n) _).le

end BadTimes
end System
end STLC3
