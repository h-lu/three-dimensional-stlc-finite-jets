/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaledSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Singular
open Average



variable {d N k : ℕ} {C t r u v : ℝ} {B : ℝ × ℝ → ℝ} {f g : ℝ → ℝ}

open Tame Tame.Radius RayHeight
variable {A V U : ℝ × ℝ → ℝ} {j : ℚ} {e : ℕ}


def Residual (A : ℝ × ℝ → ℝ) (k : ℕ) (f : ℝ → ℝ) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), |deriv f r-A (r,f r)| ≤ r^k

def PositiveLip (V : ℝ × ℝ → ℝ) (C : ℝ) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x : ℝ, |x| ≤ 2 → ∀ y : ℝ, |y| ≤ 2 →
    |V (r,x)-V (r,y)| ≤ C*|x-y|

lemma scaled_lip (h :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x : ℝ, |x| ≤ 2 → ∀ y : ℝ, |y| ≤ 2 →
      r*|window A f N (r,x)-window A f N (r,y)| ≤ C*|(f r+r^N*x)-(f r+r^N*y)|) :
    PositiveLip (slope A f N) C := by
  filter_upwards [h,self_mem_nhdsWithin] with r h hr x hx y hy
  change 0 < r at hr
  have he := h x hx y hy
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos (pow_pos hr N)] at he
  dsimp only [slope]
  rw [← sub_div,sub_sub_sub_cancel_right,← mul_sub,abs_div,abs_mul,abs_of_pos hr,
    abs_of_pos (pow_pos hr N),div_le_iff₀ (pow_pos hr N)]
  exact he.trans (by rw [mul_comm (r^N),mul_assoc])

lemma Residual.central (h : Residual A N f) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), |slope A f N (r,0)| ≤ r := by
  filter_upwards [h,self_mem_nhdsWithin] with r h hr
  change 0 < r at hr
  dsimp only [slope,window]
  rw [mul_zero,add_zero,← mul_sub,abs_div,abs_mul,abs_of_pos hr,
    abs_of_pos (pow_pos hr N),div_le_iff₀ (pow_pos hr N),abs_sub_comm]
  exact mul_le_mul_of_nonneg_left h hr.le

lemma slope_bound (hC : 0 ≤ C) (hl : PositiveLip V C)
    (he : ∀ᶠ r in 𝓝[>] (0:ℝ), |V (r,0)| ≤ r) :
    ∀ᶠ p in 𝓝 (0:ℝ × ℝ), 0 < p.1 → |V p| ≤ C*2+1 := by
  rw [PositiveLip,eventually_nhdsWithin_iff] at hl
  rw [eventually_nhdsWithin_iff] at he
  have hh : ∀ᶠ p in 𝓝 (0:ℝ × ℝ), |p.2| ≤ 2 :=
    continuousAt_snd.abs.eventually_le_const (by norm_num)
  filter_upwards [hh,continuousAt_fst.eventually hl,continuousAt_fst.eventually he,
    continuousAt_fst.eventually_le_const (by norm_num : (0:ℝ × ℝ).1 < 1)] with p hh hl he hr hp
  have h := hl hp p.2 hh 0 (by norm_num)
  rw [sub_zero] at h
  have hi := abs_sub_le (V p) (V (p.1,0)) 0
  rw [sub_zero,sub_zero] at hi
  exact hi.trans (add_le_add (h.trans (mul_le_mul_of_nonneg_left hh hC)) ((he hp).trans hr))

lemma pole_lip (hd : 0 < d) (hC : 0 ≤ C) (hl : PositiveLip V C)
    (he : ∀ᶠ r in 𝓝[>] (0:ℝ), |V (r,0)| ≤ r)
    (hp : Pole V d k) :
    ∃ (B : ℝ × ℝ → ℝ) (δ : ℝ), AnalyticAt ℝ B 0 ∧ B 0 = 0 ∧
      0 < δ ∧ Lip B δ C ∧ ∀ᶠ p in 𝓝 (0:ℝ × ℝ), 0 < p.1 → V (p.1^d,p.2) = B p := by
  obtain ⟨B,hB,hb⟩ := hp.remove hd (slope_bound hC hl he)
  have ht : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝[>] 0) (𝓝 (0:ℝ × ℝ)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have h₀ : B 0 = 0 := by
    apply tendsto_nhds_unique (hB.continuousAt.tendsto.comp ht)
    apply squeeze_zero_norm' _ ((powers hd).mono_right nhdsWithin_le_nhds)
    filter_upwards [ht.eventually hb,(powers hd).eventually he,self_mem_nhdsWithin] with t hb he ht
    rw [Real.norm_eq_abs,Function.comp_apply,← hb ht]
    exact he
  obtain ⟨δ,hδ,hδ'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hB.eventually_analyticAt.and hb)
  obtain ⟨r,hr,hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((powers hd).eventually hl)
  let b := min (min δ 2) (r/2)
  have h₁ : 0 < b := lt_min (lt_min hδ (by norm_num)) (half_pos hr)
  have h₂ : b ≤ δ := (min_le_left ..).trans (min_le_left ..)
  have h₃ : b ≤ 2 := (min_le_left ..).trans (min_le_right ..)
  have h₄ : b < r := (min_le_right ..).trans_lt (half_lt_self hr)
  refine ⟨B,b,hB,h₀,h₁,?_,hb⟩
  intro s hs x hx y hy
  have hmem (s : ℝ) (hs : s ∈ Icc 0 b) (x : ℝ) (hx : |x| ≤ b) :
      (s,x) ∈ closedBall (0:ℝ × ℝ) δ := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    exact max_le (hs.2.trans h₂) (hx.trans h₂)
  have hpos (t : ℝ) (ht : t ∈ Ioc 0 b) :
      |B (t,x)-B (t,y)| ≤ C*|x-y| := by
    have h := hr' ⟨ht.1,ht.2.trans_lt h₄⟩ x (hx.trans h₃) y (hy.trans h₃)
    rw [← (hδ' (hmem t ⟨ht.1.le,ht.2⟩ _ hx)).2 ht.1,
      ← (hδ' (hmem t ⟨ht.1.le,ht.2⟩ _ hy)).2 ht.1]
    exact h
  rcases hs.1.eq_or_lt with h|h
  · subst s
    have hc (x) (hx : |x| ≤ b) : Tendsto (fun t => B (t,x)) (𝓝[>] 0) (𝓝 (B (0,x))) :=
      (hδ' (hmem _ hs _ hx)).1.continuousAt.tendsto.comp
        ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
    exact le_of_tendsto (((hc x hx).sub (hc y hy)).abs)
      (show ∀ᶠ t in 𝓝[>] 0, _ from (eventually_mem_set.mpr
        (Ioc_mem_nhdsGT h₁)).mono hpos)
  exact hpos s ⟨h,hs.2⟩

end Singular
end STLC3
