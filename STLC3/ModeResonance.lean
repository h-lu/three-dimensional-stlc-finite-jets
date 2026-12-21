/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SingleTests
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
variable {s : Set ℝ} {P : Polynomial ℝ} {ι : Type} {M : ι → Mode} {a b c : ι}
variable {X Y Z : Space}


lemma Hit.reference {A : Mode} (h : A.Hit ν X) (hu : A.U ≠ 0) (hf : A.F = 0)
    (hg : A.G = 0) : X.2.1 + ν*X.1*X.2.2 = 0 := by
  apply (mul_eq_zero.mp (show A.U * _ = 0 from ?_)).resolve_left hu
  unfold Hit constraint b at h
  rw [hf,hg,Polynomial.eval_zero] at h
  linear_combination h

lemma Hit.carrier {A : Mode} (h : A.Hit ν X) (he : X.2.1 + ν*X.1*X.2.2 = 0) :
    A.F * X.2.2 = A.G.eval X.1 := by
  unfold Hit constraint b at h
  linear_combination A.U*he - h

lemma nonresonant (ha : ∀ n : ℕ, m = ν*(n+1) → A.G.coeff n = 0)
    (he : A.resonance ν m = 0) : A.G = 0 := by
  ext n
  have hh := A.resonance_coeff ν m n
  rw [he,Polynomial.coeff_zero] at hh
  rw [Polynomial.coeff_zero]
  rcases mul_eq_zero.mp hh.symm with hn|hn
  · exact ha n (sub_eq_zero.mp hn).symm
  exact hn

end Mode
end FastSector

namespace FastSector
open MonotoneChart Transport Transport.Sheet PlaneWeight
variable {ν m d x y r : ℝ} {q p : Space} {t : ℕ}

namespace Piece
variable {D E : Piece} {A B : Mode} {Y W : Space → Space}
open Mode
variable {ι : Type} {M : ι → Mode} {a b : ι} {s : Set ℝ}

lemma Scalar.resonance (h : D.Scalar ν m)
    (he : ∀ r ∈ Icc (0:ℝ) 1, D.v ν m r + ν*D.u ν r*D.h ν m r = 0)
    (hj : ∀ r ∈ Icc (0:ℝ) 1, A.F * D.h ν m r = A.G.eval (D.u ν r))
    (hr : r ∈ Icc (0:ℝ) 1) : (A.resonance ν m).eval (D.u ν r) = 0 := by
  have hu := h.du r hr
  have hd := ((h.dv r hr).const_mul A.F).add
    ((hu.const_mul ν).mul ((A.G.hasDerivAt _).comp r hu))
  have hx := uniqueDiffOn_Icc zero_lt_one r hr
  have hz (r) (hr : r ∈ Icc (0:ℝ) 1) :
      (0:ℝ) = A.F*D.v ν m r + ν*D.u ν r*A.G.eval (D.u ν r) := by
    rw [← hj _ hr]
    linear_combination -A.F * he r hr
  have ht := (hd.hasDerivWithinAt.congr (f₁ := Function.const ℝ (0:ℝ)) hz (hz _ hr)).derivWithin hx
  rw [derivWithin_const] at ht
  rw [resonance_eval,← hj _ hr]
  apply (mul_eq_zero.mp (show _ * deriv (D.u ν) r = 0 from ?_)).resolve_right (h.moving _ hr).ne'
  simp only [Pi.zero_apply,Function.comp_apply,← hj _ hr] at ht
  linear_combination -ht

end Piece
end FastSector

end STLC3
