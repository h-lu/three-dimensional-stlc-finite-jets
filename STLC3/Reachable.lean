/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Flow
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace System

variable {m : ℕ} {X Y : System m} {T S : ℝ}

theorem reachable_mono (X : System m) (h : S ≤ T) : X.reachable S ⊆ X.reachable T := by
  rintro x ⟨τ, hτ, hS, hx⟩
  exact ⟨τ, hτ, hS.trans h, hx⟩

theorem stlc_iff_all : X.STLC ↔ ∀ T > 0, (0 : State) ∈ interior (X.reachable T) := by
  constructor
  · rintro ⟨r, hr, h⟩ T hT
    have hs : min T (r / 2) < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)
    exact interior_mono (X.reachable_mono (min_le_left _ _))
      (h (min T (r / 2)) (lt_min hT (half_pos hr)) hs)
  · exact fun h => ⟨1, one_pos, fun t ht _ => h t ht⟩

theorem STLC.ball (h : X.STLC) (hT : 0 < T) :
    ∃ r > 0, Metric.ball (0 : State) r ⊆ X.reachable T :=
  Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (stlc_iff_all.mp h T hT))

theorem PowerBall.stlc : X.PowerBall → X.STLC := by
  rintro ⟨c, p, T₀, hc, _, hT, h⟩
  exact ⟨T₀, hT, fun t ht h' => mem_interior_iff_mem_nhds.mpr
    (Metric.mem_nhds_iff.mpr ⟨_, mul_pos hc (Real.rpow_pos_of_pos ht p), h t ht h'⟩)⟩

theorem powerBall_iff_nat : X.PowerBall ↔ ∃ (n : ℕ), 0 < n ∧ ∃ c : ℝ, 0 < c ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ball (0 : State) (c * t ^ n) ⊆ X.reachable t := by
  constructor
  · rintro ⟨c, p, T₀, hc, hp, hT, h⟩
    obtain ⟨n, hn⟩ := exists_nat_gt p
    refine ⟨n, by exact_mod_cast hp.trans hn, c, hc, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hT, Ioo_mem_nhdsGT (one_pos : (0:ℝ) < 1)] with t ht ht'
    refine (ball_subset_ball (mul_le_mul_of_nonneg_left ?_ hc.le)).trans (h t ht.1 ht.2)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht'.2.le hn.le
  · rintro ⟨n, hn, c, hc, h⟩
    obtain ⟨r, hr, hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
    refine ⟨c, n, r, hc, by exact_mod_cast hn, hr, ?_⟩
    intro t ht ht'
    rw [Real.rpow_natCast]
    exact hr' ⟨ht, ht'⟩

/-- The upper bound is uniform even over all durations below the budget. -/
theorem reachable_subset (B : Region X) (ht : B.M * T < B.r) :
    X.reachable T ⊆ closedBall 0 (B.M * T) := by
  rintro _ ⟨τ, hτ, ht', u, q, hu, hq, rfl⟩
  have h := mul_le_mul_of_nonneg_left ht' B.Mpos.le
  rw [mem_closedBall, dist_zero_right]
  exact (hq.from_zero B hu (h.trans_lt ht) (right_mem_Icc.mpr hτ)).trans h

/-- Equality of representatives on an unspecified neighborhood, simultaneously
for every field. -/
def SameGerm (X Y : System m) : Prop :=
  ∀ᶠ q in 𝓝 (0 : State), X.drift q = Y.drift q ∧ ∀ j, X.input j q = Y.input j q

theorem SameGerm.symm (h : X.SameGerm Y) : Y.SameGerm X :=
  h.mono fun _ hx => ⟨hx.1.symm, fun j => (hx.2 j).symm⟩

theorem SameGerm.reachable_subset (h : X.SameGerm Y) :
    ∀ᶠ T in 𝓝[>] (0 : ℝ), X.reachable T ⊆ Y.reachable T := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h
  let B := X.region
  have hpos := div_pos (lt_min B.rpos hε) B.Mpos
  filter_upwards [Ioo_mem_nhdsGT hpos] with T ht
  rintro _ ⟨τ, hτ, hT, u, q, hu, hq, rfl⟩
  have hM : B.M * τ < min B.r ε := by
    rw [mul_comm]
    exact (lt_div_iff₀ B.Mpos).mp (hT.trans_lt ht.2)
  obtain ⟨hr, he⟩ := lt_min_iff.mp hM
  refine ⟨τ, hτ, hT, u, q, hu, ⟨hq.initial, hq.ac, ?_⟩, rfl⟩
  filter_upwards [hq.equation, ae_restrict_mem measurableSet_Icc] with t hd ht'
  have hq' : dist (q t) 0 < ε := by
    rw [dist_zero_right]
    exact (hq.from_zero B hu hr ht').trans_lt
      ((mul_le_mul_of_nonneg_left ht'.2 B.Mpos.le).trans_lt he)
  obtain ⟨h₀, hi⟩ := hball hq'
  simpa only [velocity, h₀, hi] using hd

theorem SameGerm.reachable_eq (h : X.SameGerm Y) :
    X.reachable =ᶠ[𝓝[>] (0 : ℝ)] Y.reachable := by
  filter_upwards [h.reachable_subset, h.symm.reachable_subset] with _ h₁ h₂
  exact Subset.antisymm h₁ h₂

theorem SameGerm.stlc (h : X.SameGerm Y) (hx : X.STLC) : Y.STLC := by
  obtain ⟨r, hr, hm⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h.reachable_eq
  refine ⟨r, hr, fun t ht ht' => ?_⟩
  have eq : X.reachable t = Y.reachable t := hm ⟨ht, ht'⟩
  rw [← eq]
  exact stlc_iff_all.mp hx t ht

theorem SameGerm.powerBall (h : X.SameGerm Y) (hx : X.PowerBall) : Y.PowerBall := by
  obtain ⟨n, hn, c, hc, h'⟩ := powerBall_iff_nat.mp hx
  refine powerBall_iff_nat.mpr ⟨n, hn, c, hc, ?_⟩
  filter_upwards [h', h.reachable_subset] with _ h₁ h₂
  exact h₁.trans h₂

end System
end STLC3
