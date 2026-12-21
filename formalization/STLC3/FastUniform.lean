/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastBound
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

open Tame.Preparation
namespace Short
variable {δ' γ : ℝ}

variable {P : Model D v} {U : Sample A H}

lemma place_near (ht : Tendsto A (𝓝[>] 0) (𝓝 0)) (L : ℝ)
    {P : Space → Prop} (h : ∀ᶠ w in 𝓝 0, P w) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ w, ‖w‖ ≤ L → P (place A t w) ∧ P ((place A t w).1,0) := by
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff_ball.mp h
  have hl := (width_limit ht).const_mul (1+L)
  rw [mul_zero] at hl
  filter_upwards [self_mem_nhdsWithin,hl.eventually_lt_const hδ] with t hp hh w hw
  have hu := (place_width (A := A) hp hw).1.trans_lt hh
  refine ⟨he _ (by rwa [mem_ball,dist_zero_right]),he _ ?_⟩
  rw [mem_ball,dist_zero_right,Prod.norm_def,norm_zero]
  exact max_lt ((norm_fst_le (place A t w)).trans_lt hu) hδ

lemma place_uniform (ho : D.AxisOrder v k) (ha : LocalScale k A)
    (ht : Tendsto A (𝓝[>] 0) (𝓝 0)) (hz : X.velocity v 0 = 0) (hL : 0 < L) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ w, ‖w‖ ≤ L →
      |D.longitudinal v (place A t w)| ≤ M*width A t ∧
      |D.across v (place A t w)| ≤ M*t ∧ |D.climb v (place A t w)| ≤ M*t := by
  obtain ⟨C,hC,hc⟩ := linear_at_zero (D.longitudinal_an v) (D.still_zero hz).1
  obtain ⟨K,hK,hk⟩ := axis_bound ho ha ht hL
  obtain ⟨b,S,hS,hb⟩ := (D.pair_an v).contDiffAt.exists_lipschitzOnWith
  let M := max (C*(1+L)) ((b:ℝ)*(1+L)+K)
  refine ⟨M,lt_max_of_lt_left (by positivity),?_⟩
  filter_upwards [self_mem_nhdsWithin,hk,place_near ht L (hc.and
    (eventually_mem_set.mpr hS))] with t hp h₁ h₂ w hw
  have ht' : 0 < t := hp
  obtain ⟨h₃,h₄,h₅⟩ := place_width (A := A) ht' hw
  obtain ⟨⟨hl,hs⟩,_,hs'⟩ := h₂ w hw
  constructor
  · rw [← Real.norm_eq_abs]
    refine hl.trans ((mul_le_mul_of_nonneg_left h₃ hC.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (width_pos A ht').le
  have hh := lipschitzOnWith_iff_norm_sub_le.mp hb hs hs'
  have hu : ‖D.pair v (place A t w)‖ ≤ M*t := by
    have hd := norm_le_norm_sub_add (D.pair v (place A t w))
      (D.pair v ((place A t w).1,0))
    calc
      _ ≤ (b:ℝ)*((1+L)*t)+K*t := hd.trans (add_le_add
        (hh.trans (mul_le_mul_of_nonneg_left h₄ b.coe_nonneg)) (h₁ _ h₅))
      _ = ((b:ℝ)*(1+L)+K)*t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) ht'.le
  simpa only [pair,Prod.norm_def,Real.norm_eq_abs,max_le_iff] using hu

end Short
end Channel
end MonotoneChart
end STLC3
