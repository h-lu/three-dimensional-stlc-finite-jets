/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PowerSecant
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
variable {j k β : ℚ} {ε η : ℝ}

namespace ContactSequence
variable {H : ContactSequence A} {i l n : ℕ} {c : ℝ}

def mult (H : ContactSequence A) (d : ℝ) (i : ℕ) := psi (H.k i) d
def Q (H : ContactSequence A) (n : ℕ) (q d : ℝ) := H.sum (H.mult d) n q

variable (H) (n : ℕ)

lemma mult_one (hd : d ∈ Icc (0:ℝ) 1) (i : ℕ) : 1 ≤ H.mult d i :=
  psi_lower (H.gt i).le hd

lemma Q_zero (q d : ℝ) : H.Q 0 q d = 0 := by simp [Q,sum]

lemma Q_step (q d : ℝ) :
    H.Q (n+1) q d = H.Q n q d + psi (H.k n) d*H.c n*q^(H.k n:ℝ) :=
  H.sum_succ (H.mult d) n q

lemma Q_func : Func (fun p : ℝ × ℝ => H.Q n p.1 p.2) := by
  induction n with
  | zero => simp only [Q_zero]; exact Func.const _
  | succ n ih =>
    simp only [Q_step]
    exact ih.add ((((psi_func _).comp Func.snd).mul (Func.const _)).mul ((power_func _).comp Func.fst))

lemma P_func : Func (H.P n) := by
  induction n with
  | zero => rw [H.start]; exact Func.const _
  | succ n ih =>
    rw [H.step]
    exact ih.add ((Func.const _).mul (power_func _))

lemma Q_mul (hq : 0 ≤ q) (hd : d ∈ Ioc (0:ℝ) 1) :
    H.Q n q d*d = H.P n q-H.P n ((1-d)*q) := by
  induction n with
  | zero => simp [H.Q_zero,H.start]
  | succ n ih =>
    rw [Q_step,add_mul,ih,H.step,shift,shift]
    linarith only [congrArg (fun v => H.c n*v) (psi_coeff (H.k n) hd hq)]

lemma Q_shift (hq : 0 ≤ q) (hd : d ∈ Ioc (0:ℝ) 1) (a : ℝ) :
    (shift (H.P n) (H.k n) a q - shift (H.P n) (H.k n) a ((1-d)*q))/d =
    H.Q n q d + psi (H.k n) d*a*q^(H.k n:ℝ) := by
  rw [div_eq_iff hd.1.ne',add_mul,H.Q_mul n hq hd,shift,shift]
  linarith only [congrArg (fun v => a*v) (psi_coeff (H.k n) hd hq)]

lemma Q_bounded (q : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d ∈ Ioc (0:ℝ) 1, |H.Q n q d| ≤ K := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simp [Q_zero]⟩
  | succ n ih =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨K,hK,he⟩ := psi_bound (H.gt n).le
    refine ⟨C+K*|H.c n*q^(H.k n:ℝ)|,by positivity,?_⟩
    intro d hd
    rw [Q_step,mul_assoc (psi _ _) (H.c n)]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    exact add_le_add (h d hd) (mul_le_mul_of_nonneg_right (he d hd) (abs_nonneg _))

end ContactSequence

end Study
end System
end STLC3
