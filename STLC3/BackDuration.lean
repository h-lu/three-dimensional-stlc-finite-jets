/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BackMeet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular Division
namespace Channel
variable {m : ℕ} {F : Frame} {X : System m} {i : Label m} (D : Channel F X i)
  {v : Input m} (hv : InCube v) {u : Input m} {t s r x z a b c e C L M : ℝ}
  {k n : ℕ} {p : Pair} {w : Space} {Q P : ℝ → State} {A B H T U Z : ℝ → ℝ}

variable {D hv} {δ : ℝ} {S : Space → ℝ}
open Position

open Traverse
variable {γ : ℝ → Space} {K d : ℝ}

def duration (k : ℕ) (c : ℝ) (A : ℝ → ℝ) (t : ℝ) := t / (c/2*(A t/2)^k)

lemma Outer.duration_limit (ha : Outer k C A H) (hc : 0 < c) :
    Tendsto (duration k c A) (𝓝[>] 0) (𝓝 0) := by
  have ht := ha.small.mul_const ((2:ℝ)^k/(c/2))
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards [ha.pos] with t hp
  rw [duration,div_pow]
  field_simp

lemma Outer.guard_rate (ha : Outer k C A H) (hc : 0 < c) (K : ℝ) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ a f : ℝ, |a| ≤ K*A y → c/2*A y^k ≤ f →
      y*a < radial A y * f := by
  obtain ⟨b,hb,he⟩ := ha.log_lower
  have h₀ := ha.small.const_mul K
  rw [mul_zero] at h₀
  filter_upwards [he,ha.pos,self_mem_nhdsWithin,h₀.eventually_lt_const
    (show 0 < b*(c/2) by positivity)] with y he hy hu hh a f hl hf
  rw [← mul_div_assoc,div_lt_iff₀ (pow_pos hy k)] at hh
  calc
    y*a ≤ y*(K*A y) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hl) (le_of_lt hu)
    _ = K*y*A y := by ring
    _ < b*(c/2)*A y^k*A y := mul_lt_mul_of_pos_right hh hy
    _ = b*A y*(c/2*A y^k) := by ring
    _ ≤ radial A y*f := mul_le_mul he.le hf (by positivity) (by linarith [mul_pos hb hy])

def backward (D : Channel F X i) (hv : InCube v) (A H : ℝ → ℝ) (t s : ℝ) :=
  D.back hv A H (t,s)

lemma Outer.start (ha : Outer k C A H) (D : Channel F X i) (hv : InCube v) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), D.backward hv A H t 0 = (A t,t,Singular.height H t) := by
  filter_upwards [ha.triple.eventually D.inv.hit,
    (D.target_limit ha.close₀ ha.finite).eventually X.evolve_zero_time] with t he hh
  simp only [backward,back,ride,neg_zero,hh hv]
  exact he

lemma Outer.back_state (ha : Outer k C A H) (D : Channel F X i) :
    Tendsto (fun p : Pair => (-p.2,D.target A H p.1)) stageNear (𝓝 0) :=
  (by simpa only [neg_zero] using! stage_length.neg : Tendsto (fun p => -p.2) stageNear (𝓝 0)
  ).prodMk_nhds ((D.target_limit ha.close₀ ha.finite).comp stage_time)

lemma Outer.back_step (ha : Outer k C A H) (D : Channel F X i) (hv : InCube v) :
    ∀ᶠ p in stageNear, D.BackStep v (D.backward hv A H p.1) p.2 := by
  filter_upwards [(ha.back_state D).eventually (D.ride_derivative hv)] with p hd
  have he := hd.scomp p.2 (h := fun t => -t) (hasDerivAt_id' _).neg
  simpa only [BackStep,backward,back,Function.comp_def,neg_smul,one_smul,
    Prod.neg_mk,pair] using! he


theorem Outward.stop (O : D.Outward v k c e) (hv : InCube v) (ha : Outer k C A H)
    (hb : FiniteGerm B) (hg : D.Along v A H B) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), A t < B t →
      ∃ s ∈ Ioc 0 (duration k c A t), Meeting B H t (D.back hv A H (t,s)) ∧
        0 < (D.back hv A H (t,s)).1 := by
  obtain ⟨K,hK,hs⟩ := O.back_speed hv ha
  obtain ⟨L,_,hl⟩ := hg.defect_bound ha.finite
  have ht := ha.duration_limit O.rise
  have hc := O.rise
  filter_upwards [ha.data hb,under_cap hs ht,under_cap (ha.back_step D hv) ht,ha.start D hv,
    Motion.short_ioc (ha.guard_rate hc K),under_cap ((ha.back_limit D hv).eventually hl) ht,
    ha.pos,self_mem_nhdsWithin] with t hG hs hd h₀ hh hl hp hu he
  change 0 < t at hu
  have hf : 0 < c/2*(A t/2)^k := by positivity
  have hr : 0 < duration k c A t := div_pos hu hf
  have hmeet : ∃ s ∈ Ioc 0 (duration k c A t), Meeting B H t (D.backward hv A H t s) := by
    refine back_meet (D := D) (K := L) (v := v) hu hr hf
      (mul_div_cancel₀ _ hf.ne').symm.le h₀ he hG ?_ ?_ hl
    · intro s h
      obtain ⟨hx,_,_,hf'⟩ := hs s h
      exact ⟨hd s h,(mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hx.le k) (by positivity)).trans hf'⟩
    intro s h hy hx
    obtain ⟨_,_,ha',hf'⟩ := hs s h
    apply hh _ hy
    · rw [← hx]
      exact ha'
    rw [← hx]
    exact hf'
  obtain ⟨s,h,h'⟩ := hmeet
  exact ⟨s,h,h',(hs s (Ioc_subset_Icc_self h)).2.1⟩

end Channel
end MonotoneChart
end STLC3
