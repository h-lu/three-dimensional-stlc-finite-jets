/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SheetBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport

abbrev BasisMap := State ≃L[ℝ] State

variable {E V W : Field} {x y : State} {L : BasisMap} {F : Frame} {d c t : ℝ}

/-- Time unit d in the coordinates L. -/
def units (L : BasisMap) (d : ℝ) (V : Field) : Field := fun x => d • L (V (L.symm x))

lemma units_at (L : BasisMap) (d : ℝ) (V : Field) (x : State) :
    units L d V (L x) = d • L (V x) := by simp [units]

lemma units_analytic (L : BasisMap) (d : ℝ) (h : AnalyticAt ℝ V x) :
    AnalyticAt ℝ (units L d V) (L x) :=
  analyticAt_const.fun_smul ((L.toContinuousLinearMap.analyticAt _).comp
    (h.comp_of_eq (L.symm.toContinuousLinearMap.analyticAt _) (L.symm_apply_apply _)))

lemma linear_coordinates (L : BasisMap) (x : State) : Coordinates L L.symm x :=
  ⟨L.toContinuousLinearMap.analyticAt _,L.symm.toContinuousLinearMap.analyticAt _,
    Eventually.of_forall L.symm_apply_apply,Eventually.of_forall L.apply_symm_apply⟩

lemma units_relates (L : BasisMap) (d : ℝ) (V : Field) (x : State) :
    Relates L x (d • V) (units L d V) := by
  refine ⟨L.toContinuousLinearMap.analyticAt _,Eventually.of_forall fun y => ?_⟩
  rw [units_at,Pi.smul_apply,show fderiv ℝ L y = L.toContinuousLinearMap from
    L.toContinuousLinearMap.hasFDerivAt.fderiv,map_smul]
  rfl

lemma ad_units (L : BasisMap) (d t : ℝ) (he : AnalyticAt ℝ E x) (hv : AnalyticAt ℝ V x)
    (k : ℕ) : ad (units L d E) (units L t V) k (L x) =
      (d^k*t) • L (ad E V k x) := by
  rw [scaled_ad he hv (units_analytic L d he) (units_analytic L t hv) (units_relates ..)
    (units_relates ..),show fderiv ℝ L x = L.toContinuousLinearMap from
    L.toContinuousLinearMap.hasFDerivAt.fderiv,map_smul]
  rfl

/-- The spatial matrix descends to the horizontal quotient. The
Jacobian is nonzero but may be arbitrarily small or large. -/
def PreservesPlane (F : Frame) (L : BasisMap) :=
  ∃ a : ℝ, a ≠ 0 ∧ ∀ x y, area F (L x) (L y) = a * area F x y

lemma PreservesPlane.row (h : PreservesPlane F L) (x y v : State) (w d t : ℝ) (hw : w ≠ 0) :
    Transport.row F (w • L x) (d • L y) (t • L v) = (t/d)*Transport.row F x y v := by
  obtain ⟨a,ha,he⟩ := h
  rw [row_eq,row_eq,area_scale,area_scale,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,he,he]
  rw [mul_div_mul_left _ _ hw,mul_div_mul_comm,mul_div_mul_left _ _ ha]

namespace Sheet
variable {A : Sheet} {z : Domain} {w : ℝ}

def linear (A : Sheet) (L : BasisMap) (d c : ℝ) : Sheet where
  q u := L (A.q u)
  p u := c • (A.p u).comp L.symm.toContinuousLinearMap
  τ r := A.τ r/d

lemma linear_eq (A : Sheet) (L : BasisMap) (d c : ℝ) :
    A.linear L d c = A.convertSheet L L.symm d c := by
  have he (x : State) : fderiv ℝ L.symm x = L.symm.toContinuousLinearMap :=
    L.symm.toContinuousLinearMap.hasFDerivAt.fderiv
  simp [linear,convertSheet,he]

lemma Solves.linear (h : A.Solves V z) (L : BasisMap) (hd : d ≠ 0) (c : ℝ) :
    (A.linear L d c).Solves (units L d V) z := by
  rw [linear_eq]
  exact h.convert_solves (linear_coordinates ..) hd (units_relates ..) (units_analytic L d h.field)

lemma linear_tangent (hq : AnalyticAt ℝ A.q z) (L : BasisMap) (d c w : ℝ) :
    delta (A.linear L d c).q w z = w • L (delta A.q 1 z) := by
  rw [linear_eq,delta,state_deriv (linear_coordinates ..) hq,
    show fderiv ℝ L (A.q z) = L.toContinuousLinearMap from
      L.toContinuousLinearMap.hasFDerivAt.fderiv,delta,← map_smul,← map_smul]
  simp

end Sheet
end Transport
end STLC3
