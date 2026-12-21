/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ModePolynomials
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
variable (A B E : Mode)
variable {f g : ℝ → ℝ} {r' h : ℝ}

lemma b_rate (hf : HasDerivAt f r' r) (ν : ℝ) :
    HasDerivAt (fun x => A.b ν (f x)) (-(ν*r'*A.U)) r :=
  ((hf.const_mul ν).mul_const A.U).const_sub A.F

lemma diff_rate (hf : HasDerivAt f r' r) (hg : HasDerivAt g (-m*h*r') r) (ν : ℝ) :
    HasDerivAt (fun x => A.diff B ν (f x) (g x))
      (((A.gap B ν).derivative.eval (f r) - m*A.slope B*h)*r') r := by
  convert! (hg.const_mul (A.slope B)).add (((A.gap B ν).hasDerivAt _).comp r hf) using 1
  ring

lemma meet_rate (hf : HasDerivAt f r' r) (hg : HasDerivAt g (-m*h*r') r)
    (ha : A.constraint ν (f r) (g r) h = 0) (hb : B.constraint ν (f r) (g r) h = 0) :
    HasDerivAt (fun x => A.diff B ν (f x) (g x)) ((A.force B ν m).eval (f r)*r') r := by
  rw [A.force_eq B ν m (f r) (g r) h,ha,hb]
  simpa only [mul_zero,sub_zero,add_zero] using A.diff_rate B hf hg ν

lemma weighted_rate (hf : HasDerivAt f r' r) (hg : HasDerivAt g (-m*h*r') r)
    (ha : A.constraint ν (f r) (g r) h = 0)
    (hb : 0 < A.b ν (f r)) (hν : 0 < ν) :
    HasDerivAt (fun x => A.b ν (f x)^(-m/ν) * A.diff B ν (f x) (g x))
      (A.b ν (f r)^(-m/ν) * (A.force B ν m).eval (f r)*r') r := by
  have he := ((A.b_rate hf ν).rpow_const (p := -m/ν) (.inl hb.ne')).mul
    (A.diff_rate B hf hg ν)
  convert! he using 1
  rw [Real.rpow_sub_one hb.ne',A.force_eq B ν m (f r) (g r) h,
    A.diff_eq B ν (f r) (g r) h,ha]
  field_simp
  ring

end Mode
end FastSector

end STLC3
