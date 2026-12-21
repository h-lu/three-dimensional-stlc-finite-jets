/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastMargins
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

lemma width_power (hk : 0 < k) (h : LocalScale k A) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), (width A t)^k ≤ M*t := by
  rcases h with he|⟨M,hM,h⟩
  · exact (hk.ne' he).elim
  refine ⟨2^k*max M 1,by positivity,?_⟩
  filter_upwards [h,Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht hp
  have hh : 0 < t := hp.1
  rcases le_total t |A t| with ha|ha
  · calc
      _ ≤ (2*|A t|)^k := pow_le_pow_left₀ (width_pos A hh).le (by unfold width; linarith) _
      _ ≤ _ := by
        rw [mul_pow,mul_assoc]
        exact mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_right
          (le_max_left _ _) hh.le)) (by positivity)
  calc
    _ ≤ (2*t)^k := pow_le_pow_left₀ (width_pos A hh).le (by unfold width; linarith) _
    _ ≤ _ := by
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left ((pow_le_of_le_one hh.le hp.2.le hk.ne').trans
        (le_mul_of_one_le_left hh.le (le_max_right _ _))) (by positivity)

lemma axis_bound (ho : D.AxisOrder v k) (ha : LocalScale k A)
    (ht : Tendsto A (𝓝[>] 0) (𝓝 0)) (hL : 0 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x : ℝ, |x| ≤ L*width A t →
      ‖D.pair v (x,0)‖ ≤ K*t := by
  have ht' := (width_limit ht).const_mul L
  rw [mul_zero] at ht'
  rcases ho with ⟨_,hz⟩|⟨a,b,h⟩
  · obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff_ball.mp hz
    refine ⟨1,one_pos,?_⟩
    filter_upwards [ht'.eventually_lt_const hδ,self_mem_nhdsWithin] with t he' hp x hx
    rw [he x (by rw [mem_ball,Real.dist_eq,sub_zero]; exact hx.trans_lt he'),
      norm_zero,one_mul]
    exact le_of_lt hp
  obtain ⟨M,hM,hm⟩ := width_power h.pos ha
  obtain ⟨C,hC,hc⟩ := h.leading.bound
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff_ball.mp hc
  refine ⟨C*(L^k*M),by positivity,?_⟩
  filter_upwards [ht'.eventually_lt_const hδ,hm] with t hh hmt x hx
  refine (he x (by rw [mem_ball,Real.dist_eq,sub_zero]; exact hx.trans_lt hh)).trans ?_
  calc
    _ ≤ C*(L*width A t)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _) hC.le
    _ ≤ _ := by
      rw [mul_pow,mul_assoc C,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmt (by positivity)) hC.le

lemma place_width (ht : 0 < t) (hw : ‖w‖ ≤ L) :
    ‖place A t w‖ ≤ (1+L)*width A t ∧
    ‖place A t w - ((place A t w).1,(0:Pair))‖ ≤ (1+L)*t ∧
    |(place A t w).1| ≤ L*width A t := by
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hw
  have h₁ := (abs_add_le 1 w.1).trans (add_le_add (abs_one (α := ℝ)).le hw.1)
  have h₂ := hw.2.1.trans (le_add_of_nonneg_left zero_le_one)
  have hh : |width A t*w.2.2| ≤ L*width A t := by
    rw [abs_mul,abs_of_pos (width_pos A ht),mul_comm]
    exact mul_le_mul_of_nonneg_right hw.2.2 (width_pos A ht).le
  have hL := (abs_nonneg _).trans hw.1
  have ht' : max |t*(1+w.1)| |t*w.2.1| ≤ (1+L)*t := by
    rw [abs_mul,abs_mul,abs_of_pos ht,mul_comm (1+L)]
    exact max_le (mul_le_mul_of_nonneg_left h₁ ht.le) (mul_le_mul_of_nonneg_left h₂ ht.le)
  have hh' := mul_le_mul_of_nonneg_left (width_le A t) (by positivity : 0 ≤ 1+L)
  refine ⟨?_,?_,hh⟩
  · simp only [place,coordinates,Prod.norm_def,Real.norm_eq_abs]
    exact max_le (hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (width_pos A ht).le)) (ht'.trans hh')
  simp only [place,coordinates,Prod.mk_sub_mk,sub_self,sub_zero,Prod.norm_def,
    norm_zero,Real.norm_eq_abs]
  exact max_le (by positivity) ht'

end Short
end Channel
end MonotoneChart
end STLC3
