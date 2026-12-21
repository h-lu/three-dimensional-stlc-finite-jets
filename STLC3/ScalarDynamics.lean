/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AngularMoment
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
variable {ν m d x y r : ℝ} {q p : Space} {t : ℕ}

namespace Piece
variable {D E : Piece} {A B : Mode} {Y W : Space → Space}
namespace Laws
variable (h : D.Laws t Y)
include h

lemma value_rate (hr : r ∈ Icc (0:ℝ) 1) (ha : A.Represents t ν m d Y)
    (he : D.pay Y r = 0) :
    HasDerivAt (D.v ν m) (-m * D.h ν m r * D.rotation ν d A r) r := by
  have hx := h.x r hr
  have hv := (h.moment_rate hr ha).div ((h.qx hr).rpow_const (p := m) (.inl hx.ne'))
    (Real.rpow_pos_of_pos hx _).ne'
  have hb := h.constraint hr ha he
  rw [Mode.constraint,sub_eq_zero] at hb
  rw [he,(ha _ (h.height _ hr) hx).2] at hv
  convert! hv using 1
  rw [rotation,show -m * D.h ν m r * (D.τ / (D.q r).1 ^ d * A.b ν (D.u ν r)) =
      -m * (A.b ν (D.u ν r) * D.h ν m r) * (D.τ / (D.q r).1 ^ d) by ring,← hb]
  simp only [Mode.field,v,u,work,reducedV,Real.rpow_sub hx,Real.rpow_one]
  have h₁ := Real.rpow_pos_of_pos hx d
  have h₂ := Real.rpow_pos_of_pos hx m
  field_simp
  ring

lemma identity (hr : r ∈ Icc (0:ℝ) 1) (ha : A.Represents t ν m d Y)
    (he : D.pay Y r = 0) :
    A.b ν (D.u ν r) * D.h ν m r = A.U * D.v ν m r + A.G.eval (D.u ν r) :=
  (sub_eq_zero.mp (h.constraint hr ha he)).symm

lemma active (hr : r ∈ Icc (0:ℝ) 1) (ha : A.Represents t ν m d Y)
    (he : 0 < wind ν (D.q r) (Y (D.q r))) : 0 < A.b ν (D.u ν r) := by
  rw [(ha _ (h.height _ hr) (h.x _ hr)).2] at he
  exact A.active (h.x _ hr) he

lemma advances (hr : r ∈ Icc (0:ℝ) 1) (ha : A.Represents t ν m d Y)
    (he : 0 < wind ν (D.q r) (Y (D.q r))) (ht : 0 < D.τ) :
    0 < D.rotation ν d A r :=
  mul_pos (div_pos ht (Real.rpow_pos_of_pos (h.x r hr) _)) (h.active hr ha he)

end Laws
end Piece
end FastSector

end STLC3
