/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SegmentSwitch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K) (j : Fin n)

open Visit

open Transport


lemma price_end (hj : f.Live j) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), (f.segment j).payment (X.vertex (i j)) (s,1) = -f.toll s j := by
  filter_upwards [(after f j).slot_price after_slot hj] with s hs
  rw [Sheet.payment,f.last_state,f.last_dual]
  exact hs

lemma segment_price (hj : f.Live j) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1,
      (f.segment j).payment (X.vertex (i j)) (s,u) = -f.toll s j := by
  filter_upwards [f.segment_solves j hj,f.price_end j hj] with s hs he u hu
  exact (Sheet.full_segment hs hu s).1.trans he

lemma charge_end (h : f.Realizes P Q b c) (hj : f.Live j) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), (f.segment j).pairing s (s,1) = -(after f j).B₀ s := by
  filter_upwards [(after f j).pairing h,f.segment_solves j hj] with s hs ht
  have hg := (ht _ (right_mem_Icc.mpr zero_le_one)).state
  rw [Sheet.pairing,delta_eq hg,f.last_dual,funext (f.last_state j)]
  exact hs

lemma segment_charge (h : f.Realizes P Q b c) (hj : f.Live j) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1,
      (f.segment j).pairing s (s,u) =
        -(after f j).B₀ s + (u-1)*f.speed s j*(-f.toll s j) := by
  filter_upwards [f.segment_solves j hj,f.price_end j hj,f.charge_end j h hj,
    f.dur_analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with s hs hp ht hd u hu
  have he : s*deriv (f.segment j).τ s = f.speed s j := (radial_component hd.differentiableAt j).symm
  rw [(Sheet.full_segment hs hu s).2,he,hp,ht]

lemma toll_lower (h : f.Realizes P Q b c) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), f.price s ≤ f.toll s j := by
  filter_upwards [h.small,f.coeffs_factors,f.price_times] with s hs hf hp
  rw [← hp]
  exact le_mul_of_one_le_right hs.1.le (hf.2 j)

lemma end_small (h : f.Realizes P Q b c) :
    Tendsto (fun s => (after f j).B₀ s / f.toll s j) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,_,hh⟩ := (after f j).B₀_bounds
  have ht := ((after f j).gamma_small h).const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [f.toll_pos,hh] with s hp hs
    exact div_nonneg hs.1 (hp.1 j).le
  filter_upwards [f.toll_lower j h,h.small,hh] with s he hs hg
  change _ ≤ C*((after f j).gamma s/f.price s)
  rw [← mul_div_assoc]
  exact (div_le_div_of_nonneg_left hg.1 hs.1 he).trans
    (div_le_div_of_nonneg_right hg.2.2 hs.1.le)

lemma charge_small (h : f.Realizes P Q b c) (hj : f.Live j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1,
      |(f.segment j).pairing s (s,u)| ≤ ε*f.toll s j := by
  have hd := (component (radial_analytic f.dur_analytic) j).continuousAt.tendsto
  rw [radial_zero,Pi.zero_apply] at hd
  have ht := (f.end_small j h).abs.add (hd.abs.mono_left nhdsWithin_le_nhds)
  rw [abs_zero,add_zero] at ht
  filter_upwards [f.segment_charge j h hj,f.toll_pos,ht.eventually_lt_const hε] with s he hp ht u hu
  have hm := hp.1 j
  change |(after f j).B₀ s / f.toll s j| + |f.speed s j| < ε at ht
  rw [abs_div,abs_of_pos hm] at ht
  have hb := (div_lt_iff₀ hm).mp (lt_sub_iff_add_lt.mpr ht)
  rw [he u hu]
  apply (abs_add_le _ _).trans
  rw [abs_neg,abs_mul,abs_mul,abs_neg,abs_of_pos hm]
  have ha : |u-1| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hl := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg (f.speed s j)) ha) hm.le
  linarith

end Hierarchy.Family
end STLC3
