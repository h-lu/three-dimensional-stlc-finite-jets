/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LinearUnits
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
variable {E V W : Field} {x y : State} {L : BasisMap} {F : Frame} {d c t r : ℝ}


lemma preserves_of_vertical (hl : F.P (L (F.point 0 1)) = 0) : PreservesPlane F L := by
  let J := F.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Plane ℝ)
  let H := F.P.comp (L.toContinuousLinearMap.comp J)
  have hi (x : State) : H (F.P x) = F.P (L x) := by
    have he : J (F.P x) + F.Z x • F.point 0 1 = x := by
      change F.point (F.P x) 0 + _ = _
      rw [Frame.point,Frame.point,← map_smul,← map_add]
      simpa only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,smul_eq_mul,mul_one,
        add_zero,zero_add] using! (F.point_coord x)
    conv_rhs => rw [← he]
    rw [map_add,map_smul,map_add,map_smul,hl,smul_zero,add_zero]
    rfl
  have hh (x y : State) : area F (L x) (L y) = Turn.jac H*area F x y := by
    rw [area_eq,area_eq,← hi,← hi,Turn.apply_det]
  refine ⟨Turn.jac H,?_,hh⟩
  intro hz
  have he := hh (L.symm (F.point (Turn.basis 0) 0)) (L.symm (F.point (Turn.basis 1) 0))
  simp [area_eq,hz,Turn.basis,Turn.det] at he

namespace Sheet
variable {A : Sheet} {z : Domain} {w : ℝ}

lemma linear_coefficient (hq : AnalyticAt ℝ A.q z) (hl : PreservesPlane F L)
    (E W : Field) (d c r t : ℝ) (hw : w ≠ 0) :
    (A.linear L d c).coefficient F (units L r E) (units L t W) w z =
      (t/r)*A.coefficient F E W 1 z := by
  unfold coefficient firstRow
  rw [linear_tangent hq]
  change row F _ (units L r E (L (A.q z))) (units L t W (L (A.q z))) = _
  rw [units_at,units_at,hl.row _ _ _ w _ _ hw]

lemma linear_payment (A : Sheet) (W : Field) (L : BasisMap) (d c t : ℝ) (z : Domain) :
    (A.linear L d c).payment (units L t W) z = (c*t)*A.payment W z := by
  simp [linear,payment,units_at,mul_assoc]
  ring

lemma linear_ad (he : AnalyticAt ℝ E (A.q z)) (hv : AnalyticAt ℝ V (A.q z))
    (L : BasisMap) (c d r t : ℝ) (k : ℕ) :
    (A.linear L d c).payment (ad (units L r E) (units L t V) k) z =
      (c*(r^k*t))*A.payment (ad E V k) z := by
  simp only [linear,payment,ad_units L r t he hv,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,map_smul,smul_eq_mul,ContinuousLinearEquiv.symm_apply_apply,
    mul_assoc]
  ring

lemma linear_vertical (A : Sheet) (F : Frame) (z : Domain) (d : ℝ)
    (hv : L (F.point 0 1) = c • F.point 0 1) :
    (A.linear L d c).p z (F.point 0 1) = A.p z (F.point 0 1) := by
  have he : c • L.symm (F.point 0 1) = F.point 0 1 := by
    rw [← map_smul,← hv,L.symm_apply_apply]
  change c*(A.p z (L.symm (F.point 0 1))) = _
  rw [← smul_eq_mul,← map_smul,he]

lemma linear_rate (ha : AnalyticAt ℝ A.τ z.1) (hd : d ≠ 0) (L : BasisMap) (c w : ℝ) :
    logRate (A.linear L d c).τ z w = logRate A.τ z w := by
  simp only [logRate,linear,(ha.differentiableAt.hasDerivAt.div_const d).deriv]
  rw [← mul_div_assoc,div_div_div_cancel_right₀ hd]

end Sheet
end Transport
end STLC3
