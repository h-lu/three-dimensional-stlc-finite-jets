/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Through
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

variable {α C : ℝ} {P : State → ℝ → Prop} {u' v' : ℝ → ℝ} {p' q' : ℝ → State}

variable {β A B' u v ρ w' : ℝ}


/-- Narrow projections scale with a power greater than one. For
wide projections the selected interval adjoins the section. -/
structure Window (l : ℕ) (β A B : ℝ) : Prop where
  power : 1 ≤ β
  floor : β < l
  length : A < B
  edge : β = 1 → A ≤ 0 ∧ 0 ≤ B

def Inside (β A B y x : ℝ) := x ∈ Ioo (A*y^β) (B*y^β)

namespace Window

lemma margin (β : ℝ) (ha : A < u) (hb : v < B') :
    ∃ η ∈ Ioo (0:ℝ) 1, ∀ y : ℝ, 0 < y → ∀ r : ℝ, |r-y| ≤ η*y →
      0 < r ∧ r ≤ 2*y ∧ A*r^β < u*y^β ∧ v*y^β < B'*r^β := by
  have ht := (Real.continuousAt_rpow_const (1:ℝ) β (Or.inl one_ne_zero)).tendsto
  rw [Real.one_rpow] at ht
  have h₁ := (ht.const_mul A).eventually_lt_const (show A*1 < u by simpa)
  have h₂ := (ht.const_mul B').eventually_const_lt (show v < B'*1 by simpa)
  obtain ⟨r,hr,he⟩ := eventually_nhds_iff_ball.mp (h₁.and h₂)
  obtain ⟨η,hη,hη'⟩ := exists_between (lt_min hr one_pos)
  have hh := lt_min_iff.mp hη'
  refine ⟨η,⟨hη,hh.2⟩,?_⟩
  intro y hy p hp
  have hv := mul_lt_mul_of_pos_right hh.2 hy
  have hp' : 0 < p := by linarith only [(abs_le.mp hp).1,hv]
  have h : p/y ∈ ball (1:ℝ) r := by
    rw [mem_ball,Real.dist_eq,div_sub_one hy.ne',abs_div,abs_of_pos hy,div_lt_iff₀ hy]
    exact hp.trans_lt (mul_lt_mul_of_pos_right hh.1 hy)
  obtain ⟨h₁,h₂⟩ := he _ h
  rw [Real.div_rpow hp'.le hy.le,← mul_div_assoc,div_lt_iff₀ (Real.rpow_pos_of_pos hy _)] at h₁
  rw [Real.div_rpow hp'.le hy.le,← mul_div_assoc,lt_div_iff₀ (Real.rpow_pos_of_pos hy _)] at h₂
  exact ⟨hp',by linarith only [(abs_le.mp hp).2,hv],h₁,h₂⟩

variable (h : Window l β A B')

include h

lemma scale (hρ : 0 < ρ) (huv : u < v) :
    ∃ c : ℝ, 0 < c ∧ (c = 1 ∨ β = 1 ∧ c ≤ 1) ∧ ∀ᶠ y in 𝓝[>] (0:ℝ),
      y^l ≤ v*y^β*c-u*y^β*c ∧ -ρ*y ≤ u*y^β*c ∧ v*y^β*c ≤ ρ*y := by
  have hlen (c : ℝ) (hc : 0 < c) :
      ∀ᶠ y in 𝓝[>] (0:ℝ), y^l ≤ v*y^β*c-u*y^β*c := by
    have hp := mul_pos (sub_pos.mpr huv) hc
    filter_upwards [power_lt h.floor ((v-u)*c)⁻¹] with y hy
    rw [Real.rpow_natCast,inv_mul_lt_iff₀ hp] at hy
    linarith only [hy]
  rcases h.power.eq_or_lt with he|he
  · let C := |u|+|v|+1
    have hC : 0 < C := by unfold C; positivity
    let c := min 1 (ρ/C)
    have hc : 0 < c := lt_min one_pos (div_pos hρ hC)
    have hm : c*C ≤ ρ := (le_div_iff₀ hC).mp (min_le_right _ _)
    have h₁ : -ρ ≤ u*c := by
      unfold C at hm
      linarith only [hm,mul_le_mul_of_nonneg_right (neg_abs_le u) hc.le,
        mul_nonneg hc.le (abs_nonneg v),hc]
    have h₂ : v*c ≤ ρ := by
      unfold C at hm
      linarith only [hm,mul_le_mul_of_nonneg_right (le_abs_self v) hc.le,
        mul_nonneg hc.le (abs_nonneg u),hc]
    refine ⟨c,hc,.inr ⟨he.symm,min_le_left _ _⟩,?_⟩
    filter_upwards [hlen c hc,self_mem_nhdsWithin] with y hl hy
    refine ⟨hl,?_⟩
    rw [← he,Real.rpow_one]
    constructor
    · rw [mul_right_comm u]; exact mul_le_mul_of_nonneg_right h₁ (le_of_lt hy)
    rw [mul_right_comm v]; exact mul_le_mul_of_nonneg_right h₂ (le_of_lt hy)
  refine ⟨1,one_pos,.inl rfl,?_⟩
  filter_upwards [hlen 1 one_pos,power_lt he (-u/ρ),power_lt he (v/ρ)] with y hl h₁ h₂
  rw [Real.rpow_one,div_mul_eq_mul_div,div_lt_iff₀ hρ] at h₁ h₂
  exact ⟨hl,by linarith only [h₁],by linarith only [h₂]⟩

lemma window :
    ∃ η ∈ Ioo (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ → ∃ a b : ℝ, A < a ∧ b < B' ∧
    ∀ᶠ y in 𝓝[>] (0:ℝ),
      ∃ u v : ℝ, y^l ≤ v-u ∧ ∀ x ∈ Icc u v, |x| ≤ ρ*y ∧
        ∀ r : ℝ, |r-y| ≤ η*y → 0 < r ∧ r ≤ 2*y ∧ Inside β a b r x := by
  obtain ⟨u,hu,hu'⟩ := exists_between h.length
  obtain ⟨v,huv,hv⟩ := exists_between hu'
  obtain ⟨a,ha,ha'⟩ := exists_between hu
  obtain ⟨b,hb,hb'⟩ := exists_between hv
  obtain ⟨η,hη,hm⟩ := margin β ha' hb
  refine ⟨η,hη,?_⟩
  intro ρ hρ
  obtain ⟨c,hc,he,hb⟩ := h.scale hρ huv
  refine ⟨a*c,b*c,?_,?_,?_⟩
  · rcases he with rfl|⟨he,he'⟩
    · simpa
    exact (le_mul_of_le_one_right (h.edge he).1 he').trans_lt (mul_lt_mul_of_pos_right ha hc)
  · rcases he with rfl|⟨he,he'⟩
    · simpa
    exact (mul_lt_mul_of_pos_right hb' hc).trans_le (mul_le_of_le_one_right (h.edge he).2 he')
  filter_upwards [hb,self_mem_nhdsWithin] with y hb hy
  refine ⟨_,_,hb.1,?_⟩
  intro x hx
  have h₀ := hb.2.1.trans hx.1
  rw [neg_mul] at h₀
  refine ⟨abs_le.mpr ⟨h₀,hx.2.trans hb.2.2⟩,?_⟩
  intro r hr
  obtain ⟨hp,hp',h₁,h₂⟩ := hm y hy r hr
  have hx' := (mul_lt_mul_of_pos_right h₁ hc).trans_le hx.1
  have hx'' := hx.2.trans_lt (mul_lt_mul_of_pos_right h₂ hc)
  rw [mul_right_comm a] at hx'
  rw [mul_right_comm b] at hx''
  exact ⟨hp,hp',hx',hx''⟩

end Window

end Cut
end System
end STLC3
