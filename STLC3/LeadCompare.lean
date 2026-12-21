/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Radial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Leading
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k n : ℕ} {f : ℝ → E} {g : ℝ → H} {u : E} {v : H} {C : ℝ}

lemma positive_degree (hf : Leading k f u) (hu : u ≠ 0) (hf₀ : f 0 = 0) : 0 < k := by
  cases k with
  | succ => exact Nat.succ_pos _
  | zero =>
    obtain ⟨_,_,rfl,he⟩ := hf
    exact (hu (by simpa only [pow_zero,one_smul,hf₀] using he.self_of_nhds.symm)).elim

lemma euler [CompleteSpace E] (hf : Leading k f u) (hk : 0 < k) :
    Leading k (radial f) ((k:ℝ) • u) := by
  cases k with
  | zero => exact (Nat.not_lt_zero _ hk).elim
  | succ k =>
    have hi : Leading 1 (fun s : ℝ => s) 1 :=
      Leading.of_deriv analyticAt_id rfl (hasDerivAt_id' _)
    simpa only [Nat.add_comm 1,one_smul,Nat.cast_add,Nat.cast_one] using! hi.smul hf.deriv

lemma scaled_norm (h : Leading k f u) :
    Tendsto (fun s => ‖f s‖ / s^k) (𝓝[>] (0:ℝ)) (𝓝 ‖u‖) := by
  refine h.scaled.norm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (s^k)⁻¹),div_eq_inv_mul]

lemma nonzero_right (h : Leading k f u) (hu : u ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), f s ≠ 0 := by
  filter_upwards [h.scaled_norm.eventually_const_lt (norm_pos_iff.mpr hu)] with s hs he
  simp [he] at hs

lemma norm_le (hf : Leading k f u) (hg : Leading k g v)
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), ‖f s‖ ≤ C * ‖g s‖) : ‖u‖ ≤ C * ‖v‖ := by
  apply le_of_tendsto_of_tendsto hf.scaled_norm (hg.scaled_norm.const_mul C)
  filter_upwards [h,self_mem_nhdsWithin] with s hs hp
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hs (pow_nonneg (le_of_lt hp) _)

lemma norm_lt (hf : Leading k f u) (hg : Leading k g v) (h : ‖u‖ < C * ‖v‖) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ‖f s‖ < C * ‖g s‖ := by
  filter_upwards [hf.scaled_norm.eventually_lt (hg.scaled_norm.const_mul C) h,
    self_mem_nhdsWithin] with s hs hp
  rw [← mul_div_assoc] at hs
  exact (div_lt_div_iff_of_pos_right (pow_pos hp _)).mp hs

lemma dominated (hg : Leading k g v) (hf : AnalyticAt ℝ f 0)
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), ‖f s‖ ≤ C * ‖g s‖) :
    ∃ u, Leading k f u ∧ ‖u‖ ≤ C * ‖v‖ := by
  suffices hx : ∃ u, Leading k f u from
    hx.elim fun u hu => ⟨u,hu,hu.norm_le hg h⟩
  by_cases hz : ∀ᶠ s in 𝓝 (0:ℝ), f s = 0
  · exact ⟨0,(Leading.zero k).congr (EventuallyEq.symm hz)⟩
  obtain ⟨n,u,hu,hn⟩ := exists_of_nonzero hf hz
  rcases le_or_gt k n with he|he
  · exact hn.lower he
  have hh := hn.norm_le (hg.mono he) h
  rw [norm_zero,mul_zero] at hh
  exact ((norm_pos_iff.mpr hu).not_ge hh).elim

lemma radial_compare [CompleteSpace E] [CompleteSpace H]
    (hg : Leading k g v) (hv : v ≠ 0) (hk : 0 < k) (hf : AnalyticAt ℝ f 0)
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), ‖f s‖ ≤ C * ‖g s‖) {D : ℝ} (hd : C < D) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ‖radial f s‖ < D * ‖radial g s‖ := by
  obtain ⟨u,hu,he⟩ := hg.dominated hf h
  apply (hu.euler hk).norm_lt (hg.euler hk)
  rw [norm_smul,norm_smul,mul_left_comm D]
  exact mul_lt_mul_of_pos_left (he.trans_lt (mul_lt_mul_of_pos_right hd (norm_pos_iff.mpr hv)))
    (norm_pos_iff.mpr (by exact_mod_cast hk.ne'))

end Leading
end STLC3
