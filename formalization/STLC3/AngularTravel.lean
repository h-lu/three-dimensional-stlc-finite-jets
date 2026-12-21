/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ModeDilation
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
def u (D : Piece) (ν : ℝ) (r : ℝ) := angle ν (D.q r)
def v (D : Piece) (ν m : ℝ) (r : ℝ) := reducedV ν m (D.q r) (D.p r)
def h (D : Piece) (ν m : ℝ) (r : ℝ) := reducedH ν m (D.q r) (D.p r)
def work (D : Piece) (ν : ℝ) (r : ℝ) := moment ν (D.q r) (D.p r)
def rotation (D : Piece) (ν d : ℝ) (A : Mode) (r : ℝ) :=
  D.τ / (D.q r).1^d * A.b ν (D.u ν r)

namespace Laws
variable (h : D.Laws t Y)
include h

lemma qx (hr : r ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun a => (D.q a).1) (D.τ * (Y (D.q r)).1) r := by
  have he := fst3.hasFDerivAt.comp_hasDerivAt r (h.motion r hr)
  rw [H_eq] at he
  exact he

lemma qy (hr : r ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun a => (D.q a).2.1) (D.τ * (Y (D.q r)).2.1) r := by
  have he := snd3.hasFDerivAt.comp_hasDerivAt r (h.motion r hr)
  rw [H_eq] at he
  exact he

lemma angle_rate (hr : r ∈ Icc (0:ℝ) 1) (ha : A.Represents t ν m d Y) :
    HasDerivAt (D.u ν) (D.rotation ν d A r) r := by
  have hx := h.x r hr
  have hd := (h.qy hr).div ((h.qx hr).rpow_const (p := ν) (.inl hx.ne'))
    (Real.rpow_pos_of_pos hx _).ne'
  have hm := (ha _ (h.height _ hr) hx).2
  unfold rotation
  convert! hd using 1
  rw [hm]
  simp only [Mode.field,Mode.b,u,angle,Real.rpow_sub hx,Real.rpow_one]
  have h₁ := Real.rpow_pos_of_pos hx d
  have h₂ := Real.rpow_pos_of_pos hx ν
  field_simp

lemma constraint (hr : r ∈ Icc (0:ℝ) 1) (ha : A.Represents t ν m d Y)
    (he : D.pay Y r = 0) :
    A.constraint ν (D.u ν r) (D.v ν m r) (D.h ν m r) = 0 := by
  have hx := h.x r hr
  rw [pay,(ha _ (h.height _ hr) hx).2,A.pay hx (h.unit r hr)] at he
  exact (mul_eq_zero.mp he).resolve_left (Real.rpow_pos_of_pos hx _).ne'

end Laws
end Piece
end FastSector

end STLC3
