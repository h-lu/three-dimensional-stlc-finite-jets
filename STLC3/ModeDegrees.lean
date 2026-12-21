/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowModes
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

def resonance (ν m : ℝ) :=
  Polynomial.C (ν-m) * A.G + Polynomial.C ν * (Polynomial.X * A.G.derivative)

variable {A B E} {n : ℕ}

lemma deg_const {p : ℝ[X]} (c : ℝ) (h : p.natDegree ≤ n) :
    (Polynomial.C c * p).natDegree ≤ n :=
  natDegree_mul_le.trans (by simpa)

lemma deg_sub {p q : ℝ[X]} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    (p-q).natDegree ≤ n := (natDegree_sub_le _ _).trans (max_le hp hq)

lemma speed_degree (A : Mode) (ν : ℝ) : (A.speed ν).natDegree ≤ 1 :=
  deg_sub (by simp) (deg_const _ (by simp))

lemma gap_degree (ha : A.G.natDegree ≤ n) (hb : B.G.natDegree ≤ n) (ν : ℝ) :
    (A.gap B ν).natDegree ≤ n+1 := by
  rw [Nat.add_comm]
  exact deg_sub (natDegree_mul_le.trans (Nat.add_le_add (A.speed_degree _) hb))
    (natDegree_mul_le.trans (Nat.add_le_add (B.speed_degree _) ha))

lemma force_degree (ha : A.G.natDegree ≤ n) (hb : B.G.natDegree ≤ n) (ν m : ℝ) :
    (A.force B ν m).natDegree ≤ n :=
  natDegree_add_le_of_degree_le ((natDegree_derivative_le _).trans
    (by have := gap_degree ha hb ν; omega)) (deg_const _ (deg_sub (deg_const _ hb) (deg_const _ ha)))

lemma triple_degree (ha : A.G.natDegree ≤ n) (hb : B.G.natDegree ≤ n)
    (he : E.G.natDegree ≤ n) (ν : ℝ) : (A.triple B E ν).natDegree ≤ n+1 :=
  deg_sub (deg_const _ (gap_degree ha he ν)) (deg_const _ (gap_degree ha hb ν))

lemma resonance_degree (ha : A.G.natDegree ≤ n) (ν m : ℝ) :
    (A.resonance ν m).natDegree ≤ n+1 := by
  refine natDegree_add_le_of_degree_le (deg_const _ (ha.trans (Nat.le_succ _)))
    (deg_const _ (natDegree_mul_le.trans ?_))
  rw [natDegree_X]
  have := natDegree_derivative_le A.G
  omega

lemma resonance_eval (A : Mode) (ν m u : ℝ) :
    (A.resonance ν m).eval u = (ν-m)*A.G.eval u + ν*(u*A.G.derivative.eval u) := by
  simp [resonance]

lemma resonance_coeff (A : Mode) (ν m : ℝ) (k : ℕ) :
    (A.resonance ν m).coeff k = (ν*(k+1)-m)*A.G.coeff k := by
  rw [resonance,coeff_add,coeff_C_mul,coeff_C_mul]
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul,coeff_derivative]
    push_cast
    ring

end Mode
end FastSector

end STLC3
