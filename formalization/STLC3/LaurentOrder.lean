/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FiniteOrders
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Radius

variable {f : ℝ → ℝ} {d e : ℕ} {k j : ℤ} {p q a b : ℝ}

lemma lower_exponent (h : Tendsto (fun r => f r / r ^ p) (𝓝[>] (0:ℝ)) (𝓝 a))
    (hq : q < p) : Tendsto (fun r => f r / r ^ q) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  have hp := sub_pos.mpr hq
  have hh := h.mul (ht.rpow_const (Or.inr hp.le))
  rw [Real.zero_rpow hp.ne',mul_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  rw [Real.rpow_sub hr,← mul_div_assoc,div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr _).ne']

lemma unique_exponent (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Tendsto (fun r => f r / r ^ p) (𝓝[>] (0:ℝ)) (𝓝 a))
    (h' : Tendsto (fun r => f r / r ^ q) (𝓝[>] (0:ℝ)) (𝓝 b)) : p = q :=
  le_antisymm (le_of_not_gt fun hg => hb (tendsto_nhds_unique h' (lower_exponent h hg)))
    (le_of_not_gt fun hg => ha (tendsto_nhds_unique h (lower_exponent h' hg)))

theorem Laurent.unique (h : Laurent f d k) (h' : Laurent f e j) :
    (k:ℚ)/d = (j:ℚ)/e := by
  obtain ⟨a,ha,ht⟩ := h.scaled
  obtain ⟨b,hb,ht'⟩ := h'.scaled
  exact_mod_cast unique_exponent ha hb ht ht'

lemma Laurent.positive (h : Laurent f d k) (ht : Tendsto f (𝓝[>] 0) (𝓝 0)) : 0 < k := by
  obtain ⟨a,ha,hs⟩ := h.scaled
  have hd := h.1
  have hp : (0:ℝ) < k/d := by
    by_contra! hn
    rcases hn.eq_or_lt with he|he
    · rw [he] at hs
      exact ha (tendsto_nhds_unique (by simpa using hs : Tendsto f (𝓝[>] 0) (𝓝 a)) ht)
    exact ha (tendsto_nhds_unique hs (lower_exponent (p := 0) (by simpa using ht) he))
  have ht' : (0:ℝ) < k := by
    rw [lt_div_iff₀ (by positivity : (0:ℝ) < d),zero_mul] at hp
    exact hp
  exact_mod_cast ht'

lemma Laurent.puiseux (h : Laurent f d k) (ht : Tendsto f (𝓝[>] 0) (𝓝 0)) (h₀ : f 0 = 0) :
    RayHeight.Puiseux f := by
  have hk := h.positive ht
  obtain ⟨hd,u,hu,_,he⟩ := h
  refine ⟨d,fun s => s^k.toNat * u s,hd,(analyticAt_id.fun_pow k.toNat).fun_mul hu,h₀,
    by simp [zero_pow (show k.toNat ≠ 0 by omega)],?_⟩
  simpa only [← zpow_natCast,Int.toNat_of_nonneg hk.le] using he

end Tame.Radius
end STLC3
