/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OutwardFamily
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

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

open Tame.Radius
variable {j k β : ℚ} {ε η : ℝ} {U D : ℝ → ℝ}

lemma faster_power {n : ℕ} (hn : 0 < n) (k : ℚ) :
    ∃ j : ℚ, k < j ∧ ∀ K : ℝ, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ q : ℝ, ε^n ≤ q →
      K*ε*q^(k:ℝ) ≤ q^(j:ℝ) := by
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (by positivity : (0:ℚ) < (n:ℚ)⁻¹)
  refine ⟨k+δ,lt_add_of_pos_right k hδ,?_⟩
  intro K
  have h₁ : 0 < (δ:ℝ) := by exact_mod_cast hδ
  have h₂ : (n:ℝ)*(δ:ℝ) < 1 := by
    have hi : (δ:ℝ) < (n:ℝ)⁻¹ := by simpa only [Rat.cast_inv,Rat.cast_natCast] using
      (Rat.cast_lt.mpr hδ' : (δ:ℝ) < ((↑n:ℚ)⁻¹:ℚ))
    exact (mul_lt_mul_of_pos_left hi (by positivity : 0 < (n:ℝ))).trans_eq
      (mul_inv_cancel₀ (by positivity))
  filter_upwards [power_lt h₂ K,self_mem_nhdsWithin] with ε he hε q hq
  change 0 < ε at hε
  have hq' := (pow_pos hε n).trans_le hq
  rw [Real.rpow_one,Real.rpow_natCast_mul hε.le] at he
  rw [Rat.cast_add,Real.rpow_add hq',mul_comm (q^(k:ℝ))]
  exact mul_le_mul_of_nonneg_right (he.le.trans (Real.rpow_le_rpow (pow_pos hε n).le hq h₁.le))
    (Real.rpow_pos_of_pos hq' _).le

lemma Range.increase (h : A.Range X R C b r) (hε : ε ∈ Ioc 0 r) (hq : q ∈ Ioo 0 ε)
    (hd : d ∈ Ioc (0:ℝ) 1) (hz : |z| ≤ r) (hw : |w| ≤ r)
    (hu : |u| ≤ r) (hv : |v| ≤ r) (hc : A.slopeCost C*ε ≤ a) (hm : 0 ≤ t)
    (he : |u-z| ≤ t) (he' : |v-w| ≤ t)
    (hg : 2*a*d*t ≤ v-w-(u-z)) :
    A.value (ε*d) ((1-d)*q) q z w ≤ A.value (ε*d) ((1-d)*q) q u v := by
  have hp := inner_mem hq.1 (show d ∈ Icc (0:ℝ) 1 from ⟨hd.1.le,hd.2⟩)
  have ht : ε*d ∈ Icc 0 r := ⟨mul_nonneg hε.1.le hd.1.le,
    (mul_le_of_le_one_right hε.1.le hd.2).trans hε.2⟩
  have hh := h.change ht ⟨hp.1,hp.2.trans (hq.2.le.trans hε.2)⟩ ⟨hq.1.le,hq.2.le.trans hε.2⟩
    hz hw hu hv
  have hb := mul_le_mul_of_nonneg_left (add_le_add he he') (mul_nonneg h.slope_nonneg ht.1)
  unfold residue at hh
  linarith only [hh,hb,hg,mul_le_mul_of_nonneg_right hc (mul_nonneg hd.1.le hm)]

lemma shift_bound (hj : 0 < j) (hk : 0 < k) (hε : 0 ≤ ε)
    (hp : p ∈ Icc 0 q) (he : ε*q^(k:ℝ) ≤ q^(j:ℝ)) :
    |(f p+p^(j:ℝ))-(f p+ε*p^(k:ℝ))| ≤ q^(j:ℝ) := by
  have h₁ := Real.rpow_le_rpow hp.1 hp.2 (by exact_mod_cast hj.le : (0:ℝ) ≤ j)
  have h₂ := Real.rpow_le_rpow hp.1 hp.2 (by exact_mod_cast hk.le : (0:ℝ) ≤ k)
  apply abs_sub_le_iff.mpr
  constructor
  · linarith only [h₁,mul_nonneg hε (Real.rpow_nonneg hp.1 (k:ℝ))]
  · linarith only [he,mul_le_mul_of_nonneg_left h₂ hε,Real.rpow_nonneg hp.1 (j:ℝ)]


/-- If the whole positive half line of coefficients belongs to the
upper class, the order can be increased strictly. -/
theorem upper_higher (ha : A.Valid X) (hf : Puiseux f) (hk : 0 < k)
    (hu : ∀ c : ℝ, 0 < c → A.Upper (fun p => f p+c*p^(k:ℝ))) :
    ∃ j : ℚ, k < j ∧ A.Upper (fun p => f p+p^(j:ℝ)) := by
  obtain ⟨n,hn,he⟩ := vary_upper ha hf (Puiseux.power hk) hu
  obtain ⟨j,hj,hm⟩ := faster_power hn k
  have hj' := hk.trans hj
  obtain ⟨c,_,hc,_,hs⟩ := power_secants hj'
  obtain ⟨_,K,_,hK,hs'⟩ := power_secants hk
  obtain ⟨R,C,b,r,h⟩ := ha.range
  refine ⟨j,hj,Eventually.frequently ?_⟩
  filter_upwards [he,hm 1,hm (2*K/c),Ioo_mem_nhdsGT h.radius,Ioo_mem_nhdsGT one_pos,
    small_shift hf (Puiseux.power hk) h.radius,small_height (hf.add (Puiseux.power hj')) h.radius,
    h.small_slope (show 0 < c/4 by positivity)] with ε he h₁ h₂ hε hε' hv hw hsmall
  obtain ⟨q,hq,d,hd,hb,hg⟩ := he
  have ha := h₁ q hb
  rw [one_mul] at ha
  have hc' := h₂ q hb
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hc] at hc'
  have hd' : d ∈ Icc (0:ℝ) 1 := ⟨hd.1.le,hd.2⟩
  have hp := inner_mem hq.1 hd'
  have hp' : (1-d)*q ∈ Icc 0 ε := ⟨hp.1,hp.2.trans hq.2.le⟩
  have hq' : q ∈ Icc 0 ε := ⟨hq.1.le,hq.2.le⟩
  have hv' := hv ε ⟨by linarith only [hε.1],hε'.2.le⟩
  refine ⟨q,hq,d,hd,hg.trans_le (h.increase ⟨hε.1,hε.2.le⟩ hq hd
    (hv' _ hp') (hv' _ hq') (hw _ hp') (hw _ hq') hsmall
    (Real.rpow_pos_of_pos hq.1 (j:ℝ)).le (shift_bound hj' hk hε.1.le hp ha)
    (shift_bound hj' hk hε.1.le (right_mem_Icc.mpr hq.1.le) ha) ?_)⟩
  linarith only [(hs q hq.1 d hd').1,mul_le_mul_of_nonneg_left (hs' q hq.1 d hd').2 hε.1.le,
    mul_le_mul_of_nonneg_left hc' hd.1.le]

theorem lower_higher (ha : A.Valid X) (hf : Puiseux f) (hk : 0 < k)
    (hl : ∀ c : ℝ, 0 < c → A.Lower (fun p => f p-c*p^(k:ℝ))) :
    ∃ j : ℚ, k < j ∧ A.Lower (fun p => f p-p^(j:ℝ)) := by
  simp only [Lower,sub_eq_add_neg,neg_add,neg_neg] at hl ⊢
  exact upper_higher ha.flip hf.neg hk hl

end Study
end System
end STLC3
