/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AxisPayment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

variable {P : Pattern C} {S : Spot}

namespace Pattern.Valid
variable (hv : P.Valid)
include hv

lemma U_sign (hi : (i,true) ∈ P.roles) : C.U i = |C.U i| * C.ε := by
  have he := (abs_of_pos (hv.radial i hi))
  rw [abs_mul,show |C.ε| = 1 from Fan.sign_abs _,one_mul] at he
  rw [he,mul_right_comm,C.ε_sq,one_mul]

lemma side_sign (hi : (i,false) ∈ P.roles) :
    C.side i (V.height i) = |C.side i (V.height i)| * (-C.ε) := by
  have he := (abs_of_pos (hv.vertical i hi))
  rw [abs_mul,abs_neg,show |C.ε| = 1 from Fan.sign_abs _,one_mul] at he
  rw [he,mul_right_comm,neg_mul_neg,C.ε_sq,one_mul]

lemma d_size (hi : (i,true) ∈ P.roles) (S : Spot) : C.d₀ i S ≍ₐ S.x :=
  C.unit_size (hv.speed hi) S

lemma l_size (hi : (i,false) ∈ P.roles) (S : Spot) :
    C.l₀ i S ≍ₐ S.y/S.x^(V.height i) := C.unit_size (hv.speed hi) S

lemma d_pay (hi : (i,true) ∈ P.roles) (S : Spot) :
    C.d₀ i S*scalar tiny (C.U i)*S.px = -S.P C := by
  have hn : scalar tiny |C.U i| ≠ 0 := scalar_nonzero (hv.speed hi)
  have he : scalar tiny (C.U i) = scalar tiny |C.U i| * C.sign :=
    congrArg (scalar tiny) (hv.U_sign hi)
  rw [C.d_eq,he,← mul_assoc,div_mul_cancel₀ _ hn,Spot.P,neg_mul,neg_neg,mul_comm S.x,mul_assoc]
  rfl

lemma l_pay (hi : (i,false) ∈ P.roles) (h : S.Report P) :
    C.l₀ i S*(scalar tiny (C.side i (V.height i))*S.size V i)*S.py = -S.Q C := by
  have hn : scalar tiny |C.side i (V.height i)| ≠ 0 := scalar_nonzero (hv.speed hi)
  have he : scalar tiny (C.side i (V.height i)) = scalar tiny |C.side i (V.height i)| * (-C.sign) :=
    congrArg (scalar tiny) (hv.side_sign hi)
  rw [C.l_eq,he,Spot.size,(h.lateral hi).1]
  change _*((_*_)*(S.x^(V.height i)))*_ = _
  rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ hn,mul_right_comm _ (-C.sign),div_mul_cancel₀ _
    (pow_ne_zero _ h.xp.ne'),mul_comm S.y,mul_assoc,neg_mul]
  rfl

lemma l_radial (hi : (i,false) ∈ P.roles) (h : S.Report P) (hx : X.vertex i 0 ≠ 0) :
    C.l₀ i S ≪ₐ S.x :=
  (hv.l_size hi S).1.faint (((h.lateral hi).2.2 hx).div (pow_ne_zero _ h.xp.ne'))

end Pattern.Valid
end FastSector

end STLC3
