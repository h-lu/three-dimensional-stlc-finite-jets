/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ThresholdMap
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

variable {A : Study} {r p q z w u v t d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

open Tame.Radius
variable {j k β : ℚ} {ε η : ℝ} {U D : ℝ → ℝ}

namespace MarginRange
variable (h : A.MarginRange X R C b r ε q d)
include h

lemma time : ε*d ∈ Icc 0 r :=
  ⟨mul_nonneg h.small.1.le h.drop.1.le,(mul_le_of_le_one_right h.small.1.le h.drop.2).trans h.small.2⟩

lemma inside : (1-d)*q ∈ Icc 0 r :=
  have h' := inner_mem h.outer.1 (show d ∈ Icc (0:ℝ) 1 from ⟨h.drop.1.le,h.drop.2⟩)
  ⟨h'.1,h'.2.trans h.outer.2⟩

lemma outside : q ∈ Icc 0 r := ⟨h.outer.1.le,h.outer.2⟩

lemma slope_bound (z u v w : ℝ) :
    |A.slopeMap r ε q d z v - A.slopeMap r ε q d u w| ≤
      1/16*(2*|z-u|+|v-w|) := by
  have hc := clamp_le h.radius.le
  have he := h.toRange.change_abs h.time h.inside h.outside (hc (z-d*v)) (hc z) (hc (u-d*w)) (hc u)
  have ht := add_le_add (clamp_sub r (u-d*w) (z-d*v)) (clamp_sub r u z)
  have hs : |u-d*w-(z-d*v)| ≤ |u-z|+|v-w| := by
    rw [show u-d*w-(z-d*v) = (u-z)+d*(v-w) by ring]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul,abs_of_pos h.drop.1]
    exact mul_le_of_le_one_left (abs_nonneg _) h.drop.2
  have hb := he.trans (mul_le_mul_of_nonneg_left ht
    (mul_nonneg h.toRange.slope_nonneg h.time.1))
  rw [abs_sub_comm u z,← mul_assoc] at hb
  rw [abs_sub_comm u z] at hs
  unfold slopeMap
  rw [← sub_div,abs_div,abs_of_pos h.drop.1,neg_sub_neg,abs_sub_comm,div_le_iff₀ h.drop.1]
  have hl := mul_le_mul_of_nonneg_right h.slope
    (mul_nonneg h.drop.1.le (add_nonneg (abs_nonneg (u-d*w-(z-d*v))) (abs_nonneg (z-u))))
  linarith only [hb,hl,mul_le_mul_of_nonneg_right hs h.drop.1.le]

lemma contraction (z : ℝ) : ContractingWith (1/16) (A.slopeMap r ε q d z) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul (fun v w => ?_)⟩
  simpa [Real.dist_eq] using h.slope_bound z z v w

lemma fixed (z : ℝ) :
    A.slopeMap r ε q d z (A.threshold r (((ε,d),q),z)) = A.threshold r (((ε,d),q),z) := by
  have hc := h.contraction z
  have h₁ : {v | A.slopeMap r ε q d z v = v} = {ContractingWith.fixedPoint _ hc} := by
    ext v
    exact ⟨hc.fixedPoint_unique,fun he => he.symm ▸ hc.fixedPoint_isFixedPt⟩
  unfold threshold
  dsimp only
  rw [h₁,csSup_singleton]
  exact hc.fixedPoint_isFixedPt

lemma lipschitz (z u : ℝ) :
    |A.threshold r (((ε,d),q),z) - A.threshold r (((ε,d),q),u)| ≤ 1/4*|z-u| := by
  have hh := h.slope_bound z u (A.threshold r (((ε,d),q),z)) (A.threshold r (((ε,d),q),u))
  rw [h.fixed,h.fixed] at hh
  linarith only [hh,abs_nonneg (z-u)]

lemma strict (z v : ℝ) :
    A.threshold r (((ε,d),q),z) < v ↔ A.slopeMap r ε q d z v < v := by
  have hh := h.slope_bound z z (A.threshold r (((ε,d),q),z)) v
  rw [h.fixed,sub_self,abs_zero] at hh
  have hu := abs_le.mp hh
  by_cases ht : A.threshold r (((ε,d),q),z) < v
  · rw [abs_of_neg (sub_neg.mpr ht)] at hu
    exact iff_of_true ht (by linarith only [hu.1,ht])
  rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp ht))] at hu
  exact iff_of_false ht (not_lt.mpr (by linarith only [hu.2,not_lt.mp ht]))


lemma test (hz : |z| ≤ r) (hw : |w| ≤ r) :
    0 < A.value (ε*d) ((1-d)*q) q w z ↔
    A.threshold r (((ε,d),q),z) < (z-w)/d := by
  rw [h.strict,slopeMap,mul_div_cancel₀ _ h.drop.1.ne',sub_sub_cancel,
    clamp_eq hw,clamp_eq hz,div_lt_div_iff_of_pos_right h.drop.1,residue]
  constructor <;> intro hx <;> linarith only [hx]

lemma bound (z : ℝ) :
    |A.threshold r (((ε,d),q),z)| ≤ A.price*q*‖A.dir‖+2*‖A.frame.Z‖*C*ε := by
  have ht := h.fixed z
  have hl := h.toRange.value_bound h.time h.inside h.outside (clamp_le h.radius.le (z-d*A.threshold r (((ε,d),q),z)))
    (clamp_le h.radius.le z)
  have he : ‖((1-d)*q) • A.dir - q • A.dir‖ = d*q*‖A.dir‖ := by
    rw [← sub_smul,show (1-d)*q-q = -(d*q) by ring,norm_smul,norm_neg,
      Real.norm_of_nonneg (mul_nonneg h.drop.1.le h.outer.1.le)]
  rw [he] at hl
  unfold slopeMap residue at ht
  rw [div_eq_iff h.drop.1.ne'] at ht
  have hp := mul_nonneg (mul_nonneg (mul_nonneg h.pos.le h.outer.1.le) (norm_nonneg A.dir))
    h.drop.1.le
  have hc := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (norm_nonneg A.frame.Z)) h.toRange.coeff.le) h.small.1.le) h.drop.1.le
  apply abs_le.mpr
  constructor <;> apply le_of_mul_le_mul_right _ h.drop.1 <;>
    linarith only [hl.1,hl.2,ht,hp,hc]

end MarginRange

end Study
end System
end STLC3
