/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AngularMode
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open MonotoneChart Transport Transport.Sheet PlaneWeight
variable {ν m d x y u r : ℝ} {q p : Space} {t : ℕ}

namespace Mode
open Polynomial
variable (A B C : Mode)

def Represents (t : ℕ) (ν m d : ℝ) (Y : Space → Space) :=
  ∀ q, Ground t q → 0 < q.1 →
    AnalyticAt ℝ Y q ∧ Y q = A.field ν m d q

def dilate (ν : ℝ) (q : Space) (x : ℝ) : Space :=
  (x*q.1,x^ν*q.2.1,q.2.2)

lemma dilate_one (ν : ℝ) (q : Space) : dilate ν q 1 = q := by simp [dilate]

lemma dilate_deriv (ν : ℝ) (q : Space) :
    HasDerivAt (dilate ν q) (generator ν q) 1 := by
  have h := ((hasDerivAt_id' (1:ℝ)).mul_const q.1).prodMk
    ((((hasDerivAt_id' (1:ℝ)).rpow_const (p := ν) (.inl one_ne_zero)).mul_const q.2.1).prodMk
      (hasDerivAt_const (1:ℝ) q.2.2))
  simpa [generator] using! h

lemma angle_dilate (hq : 0 < q.1) (hx : 0 < x) (ν : ℝ) :
    angle ν (dilate ν q x) = angle ν q := by
  simp only [angle,dilate,Real.mul_rpow hx.le hq.le]
  exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos hx ν).ne'

lemma radial_power (a b : ℝ) :
    HasDerivAt (fun x : ℝ => x^a*b) (a*b) 1 := by
  simpa using ((hasDerivAt_id' (1:ℝ)).rpow_const (p := a) (.inl one_ne_zero)).mul_const b

lemma dilate_field (hq : 0 < q.1) (hx : 0 < x) (ν m d : ℝ) :
    A.field ν m d (dilate ν q x) =
      let Y := A.field ν m d q
      (x^(1-d)*Y.1,x^(ν-d)*Y.2.1,x^(m-d)*Y.2.2) := by
  simp only [field,angle_dilate hq hx]
  simp only [dilate,Real.mul_rpow hx.le hq.le,mul_assoc]

variable {A} {Y : Space → Space}

lemma Represents.euler (h : A.Represents t ν m d Y)
    (hg : Ground t q) (hq : 0 < q.1) :
    fderiv ℝ Y q (generator ν q) =
      ((1-d)*(Y q).1,(ν-d)*(Y q).2.1,(m-d)*(Y q).2.2) := by
  have hd := (h _ hg hq).1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _
    (dilate_deriv ν q) (dilate_one _ _).symm
  apply hd.unique
  apply ((radial_power (1-d) (Y q).1).prodMk
    ((radial_power (ν-d) (Y q).2.1).prodMk (radial_power (m-d) (Y q).2.2))).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (zero_lt_one (α := ℝ))] with x hx
  rw [Function.comp_apply,(h _ (show Ground t (dilate ν q x) from hg) (mul_pos hx hq)).2,
    A.dilate_field hq hx,(h _ hg hq).2]

end Mode
end FastSector

end STLC3
