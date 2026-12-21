/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScalarDynamics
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

def speed (ν : ℝ) := Polynomial.C A.F - Polynomial.C (ν*A.U) * Polynomial.X
def slope := B.U*A.F - A.U*B.F
def gap (ν : ℝ) := A.speed ν * B.G - B.speed ν * A.G
def force (ν m : ℝ) :=
  derivative (A.gap B ν) + Polynomial.C m * (Polynomial.C A.U * B.G - Polynomial.C B.U * A.G)
def triple (ν : ℝ) :=
  Polynomial.C (A.slope B) * A.gap E ν - Polynomial.C (A.slope E) * A.gap B ν

def diff (ν u v : ℝ) := A.slope B*v + (A.gap B ν).eval u
def tilt (ν m u h : ℝ) := A.G.derivative.eval u + (ν-m)*A.U*h

lemma speed_eval (ν u : ℝ) : (A.speed ν).eval u = A.b ν u := by
  simp [speed,b]; ring

lemma slope_eq (ν u : ℝ) :
    A.slope B = B.U*A.b ν u - A.U*B.b ν u := by unfold slope b; ring

lemma gap_eval (ν u : ℝ) :
    (A.gap B ν).eval u = A.b ν u*B.G.eval u - B.b ν u*A.G.eval u := by
  simp [gap,speed_eval]

lemma diff_eq (ν u v h : ℝ) : A.diff B ν u v =
    A.b ν u * B.constraint ν u v h - B.b ν u * A.constraint ν u v h := by
  rw [diff,A.slope_eq B ν u,A.gap_eval]
  unfold constraint
  ring

lemma diff_swap (ν u v : ℝ) : A.diff B ν u v = - B.diff A ν u v := by
  rw [A.diff_eq B ν u v 0,B.diff_eq A ν u v 0]; ring

lemma force_eq (ν m u v h : ℝ) :
    (A.force B ν m).eval u =
      (A.gap B ν).derivative.eval u - m*A.slope B*h +
        m*(A.U*B.constraint ν u v h - B.U*A.constraint ν u v h) := by
  rw [force,A.slope_eq B ν u]
  simp only [eval_add,eval_mul,eval_sub,eval_C,constraint]
  ring

lemma force_swap (ν m : ℝ) : A.force B ν m = -B.force A ν m := by
  simp only [force,gap,derivative_sub]
  ring

lemma tilt_eq (ν m u : ℝ) {v h : ℝ}
    (ha : A.constraint ν u v h = 0) (hb : B.constraint ν u v h = 0) :
    (A.force B ν m).eval u = A.b ν u * B.tilt ν m u h - B.b ν u * A.tilt ν m u h := by
  rw [A.force_eq B ν m u v h,ha,hb,A.slope_eq B ν u]
  have he : A.slope B * h = B.U*A.G.eval u - A.U*B.G.eval u := by
    rw [A.slope_eq B ν u]
    unfold constraint at ha hb
    linear_combination A.U*hb - B.U*ha
  rw [A.slope_eq B ν u] at he
  simp only [gap,derivative_sub,derivative_mul,eval_sub,eval_add,eval_mul,
    speed,derivative_C,derivative_X,eval_zero,eval_one,eval_C,eval_X,tilt,b] at *
  linear_combination -ν*he

lemma triple_eq (ν u v : ℝ) : (A.triple B E ν).eval u =
    A.slope B * A.diff E ν u v - A.slope E * A.diff B ν u v := by
  simp only [triple,diff,eval_sub,eval_mul,eval_C]
  ring

end Mode
end FastSector

end STLC3
