/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PuiseuxHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace RayHeight
variable {n k : ℕ} {f u : ℝ → ℝ} {c ε r δ : ℝ}

lemma inner_root (hn : 0 < n) (hr : 0 < r) (hδ : δ ∈ Icc (0:ℝ) 1) :
    root n ((1-δ)*r) ∈ Icc 0 (root n r) := by
  have hp := mul_nonneg (sub_nonneg.mpr hδ.2) hr.le
  exact ⟨root_nonneg _ hp,Real.rpow_le_rpow hp
    (mul_le_of_le_one_left hr.le (sub_le_self _ hδ.1)) (by positivity)⟩

lemma root_power (hr : 0 ≤ r) (n k : ℕ) :
    r^((k:ℝ)/n) = (root n r)^k := by
  rw [div_eq_mul_inv,mul_comm,Real.rpow_mul_natCast hr]
  rfl

/-- Uniform even for an inner radius depending on r. -/
theorem Expansion.secants (hf : Expansion f n u) (hk : 0 < k) (hu : Leading k u c)
    (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ p ∈ Icc 0 r,
      |(f r - f p) - c*(r^((k:ℝ)/n) - p^((k:ℝ)/n))| ≤
        ε*(r^((k:ℝ)/n) - p^((k:ℝ)/n)) := by
  filter_upwards [(root_near hf.pos).eventually (hu.secant hk hε),
    (root_near hf.pos).eventually hf.closed,hf.repr,self_mem_nhdsWithin] with r hs he hr hr₀ p hp
  have ht : root n p ∈ Icc 0 (root n r) :=
    ⟨root_nonneg _ hp.1,Real.rpow_le_rpow hp.1 hp.2 (by positivity)⟩
  have h := he _ ht
  rw [root_pow hf.pos hp.1] at h
  rw [hr,h,root_power (show 0 < r from hr₀).le,root_power hp.1]
  exact hs _ ht

lemma power_change (hn : 0 < n) (hk : 0 < k) (hr : 0 < r) (hδ : δ ∈ Icc (0:ℝ) 1) :
    δ/n * r^((k:ℝ)/n) ≤ r^((k:ℝ)/n) - ((1-δ)*r)^((k:ℝ)/n) ∧
    r^((k:ℝ)/n) - ((1-δ)*r)^((k:ℝ)/n) ≤ k*δ*r^((k:ℝ)/n) := by
  have hp := mul_nonneg (sub_nonneg.mpr hδ.2) hr.le
  have ht := inner_root hn hr hδ
  have hx := root_pos n hr
  have he := compare_powers hk hn (ratio_mem hx ht)
  rw [div_pow _ _ n,root_pow hn hr.le,root_pow hn hp,mul_div_cancel_right₀ _ hr.ne',
    sub_sub_cancel] at he
  rw [root_power hr.le,root_power hp,ratio hx ht]
  exact ⟨mul_le_mul_of_nonneg_right he.1 (pow_nonneg hx.le _),
    mul_le_mul_of_nonneg_right he.2 (pow_nonneg hx.le _)⟩

lemma inner_mem (hr : 0 < r) (hδ : δ ∈ Icc (0:ℝ) 1) : (1-δ)*r ∈ Icc 0 r :=
  ⟨mul_nonneg (sub_nonneg.mpr hδ.2) hr.le,mul_le_of_le_one_left hr.le (sub_le_self _ hδ.1)⟩

theorem Expansion.positive_change (hf : Expansion f n u) (hk : 0 < k) (hc : 0 < c)
    (hu : Leading k u c) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ δ ∈ Icc (0:ℝ) 1,
      c/2*(δ/n * r^((k:ℝ)/n)) ≤ f r - f ((1-δ)*r) ∧
      f r - f ((1-δ)*r) ≤ (2*c)*(k*δ*r^((k:ℝ)/n)) := by
  filter_upwards [hf.secants hk hu (half_pos hc),self_mem_nhdsWithin] with r hs hr δ hδ
  change 0 < r at hr
  have he := abs_le.mp (hs _ (inner_mem hr hδ))
  obtain ⟨hl,hu⟩ := power_change hf.pos hk hr hδ
  have hp := Real.rpow_nonneg hr.le ((k:ℝ)/n)
  have hd := hδ.1
  have hz := (show 0 ≤ δ/n * r^((k:ℝ)/n) by positivity).trans hl
  constructor
  · exact (mul_le_mul_of_nonneg_left hl (half_pos hc).le).trans (by linarith only [he.1])
  exact le_trans (by linarith only [he.2,mul_nonneg hc.le hz])
    (mul_le_mul_of_nonneg_left hu (by positivity))


lemma Expansion.positive_bound (hf : Expansion f n u) (hk : 0 < k) (hc : 0 < c)
    (hu : Leading k u c) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), c/2*r^((k:ℝ)/n) ≤ f r ∧ f r ≤ 2*c*r^((k:ℝ)/n) := by
  have hn := hf.pos
  filter_upwards [hf.secants hk hu (half_pos hc),self_mem_nhdsWithin] with r hs hr
  change 0 < r at hr
  have he := hs 0 (left_mem_Icc.mpr hr.le)
  rw [hf.origin,sub_zero,Real.zero_rpow (by positivity),sub_zero] at he
  obtain ⟨hl,hh⟩ := abs_le.mp he
  constructor
  · linarith only [hl]
  linarith only [hh,mul_nonneg hc.le (Real.rpow_nonneg hr.le ((k:ℝ)/n))]

/-- The gain margin lost by a perturbation of the initial height is
smaller than the secant gain when the time divided by the relative
drop is small enough. -/
theorem Puiseux.relative (hf : Puiseux f) (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < f r) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ δ ∈ Icc (0:ℝ) 1,
      0 ≤ f ((1-δ)*r) ∧ a*δ*f r ≤ f r - f ((1-δ)*r) := by
  obtain ⟨n,u,hf⟩ := hf
  obtain ⟨k,hk,c,hc,hu⟩ := hf.lead hp
  obtain ⟨t,ht,ht'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr hf.pos
  refine ⟨(4*n:ℝ)⁻¹,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT ht,hf.positive_change hk hc hu,hf.positive_bound hk hc hu]
    with r hr hs hb δ hδ
  constructor
  · have hm := inner_mem hr.1 hδ
    rcases hm.1.eq_or_lt with he|he
    · rw [← he,hf.origin]
    exact (ht' ⟨he,hm.2.trans_lt hr.2⟩).le
  apply le_trans _ (hs δ hδ).1
  refine (mul_le_mul_of_nonneg_left hb.2 (mul_nonneg (by positivity) hδ.1)).trans_eq ?_
  rw [div_eq_mul_inv]
  ring

end RayHeight
end STLC3
