/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.JumpExceptions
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

/-- The constants and polynomial which remain after removing the radial powers. -/
structure Mode where
  U : ℝ
  F : ℝ
  G : Polynomial ℝ

def angle (ν : ℝ) (q : Space) := q.2.1/q.1^ν
def generator (ν : ℝ) (q : Space) : Space := (q.1,ν*q.2.1,0)
def moment (ν : ℝ) (q p : Space) := dot3 p (generator ν q)
def reducedV (ν m : ℝ) (q p : Space) := moment ν q p / q.1^m
def reducedH (ν m : ℝ) (q p : Space) := -(q.1^ν * p.2.1 / q.1^m)

lemma moment_eq (ν : ℝ) (q p : Space) :
    moment ν q p = q.1*p.1 + ν*q.2.1*p.2.1 := by simp [moment,dot3,generator]

namespace Mode
open Polynomial
variable (A B C : Mode)

def b (ν u : ℝ) := A.F - ν*u*A.U
def constraint (ν u v h : ℝ) := A.U*v + A.G.eval u - A.b ν u*h
def field (ν m d : ℝ) (q : Space) : Space :=
  (q.1^(1-d)*A.U,q.1^(ν-d)*A.F,q.1^(m-d)*A.G.eval (angle ν q))

lemma wind_eq (hx : 0 < q.1) (ν m d : ℝ) :
    wind ν q (A.field ν m d q) =
      q.1 * (q.1^ν/q.1^d) * A.b ν (angle ν q) := by
  simp only [wind,field,Real.rpow_sub hx,Real.rpow_one,b,angle]
  have hν := Real.rpow_pos_of_pos hx ν
  have hd := Real.rpow_pos_of_pos hx d
  field_simp

lemma active (hx : 0 < q.1) (he : 0 < wind ν q (A.field ν m d q)) :
    0 < A.b ν (angle ν q) := by
  rw [A.wind_eq hx] at he
  exact pos_of_mul_pos_right he (mul_pos hx (div_pos (Real.rpow_pos_of_pos hx _)
    (Real.rpow_pos_of_pos hx _))).le

lemma pay (hx : 0 < q.1) (hp : p.2.2 = 1) (ν m d : ℝ) :
    dot3 p (A.field ν m d q) = q.1^(m-d) *
      A.constraint ν (angle ν q) (reducedV ν m q p) (reducedH ν m q p) := by
  simp only [dot3,field,hp,Real.rpow_sub hx,Real.rpow_one,constraint,b,angle,
    reducedV,reducedH,moment_eq]
  have hν := Real.rpow_pos_of_pos hx ν
  have hm := Real.rpow_pos_of_pos hx m
  have hd := Real.rpow_pos_of_pos hx d
  field_simp
  ring

end Mode
end FastSector

end STLC3
