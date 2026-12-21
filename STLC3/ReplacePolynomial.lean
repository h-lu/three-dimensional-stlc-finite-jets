/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ReplaceHit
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


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

open PolynomialFlow Lens.Model
variable {w : PlaneWeight} {L : ℕ} {J : Individual C i}
    {A : C.Model w 0 L i} {B : BoxTime → Space} {P₀ : FastSector.Pattern C}
    {q : ℝ → Space} {γ : ℝ → ℝ} {u₀ t : ℝ}


def Individual.ratio (J : Individual C i) (r : ℝ) := r^J.a.toNat / (J.b:ℝ)

lemma PolynomialFlow.primitive_zero (n : ℕ) (a t : ℝ) (ha : a ≠ 0) :
    primitive n 0 a t = t*(t*a)^n/((n:ℝ)+1) := by
  have he := factor n 0 a t
  rw [zero_add,zero_pow (Nat.succ_ne_zero n),sub_zero,pow_succ] at he
  apply mul_right_cancel₀ (mul_ne_zero (by positivity : (n:ℝ)+1 ≠ 0) ha)
  rw [he]
  field_simp

lemma Individual.product (J : Individual C i) (ha : 0 < J.a) (r : ℝ) :
    r^J.key.1 = r^J.a.toNat * r^V.height i := by
  rw [← pow_add]
  congr 1
  unfold a at *
  omega

namespace Spot.Zoom
variable (Z : S.Zoom w L)

def travel (C : Lens V) (i : Label m) (r : ℝ) := (1/r^V.height i)*Z.step C i

def launchAt (r : ℝ) : Space := (r*(Z.q 0).1,0,0)

lemma tilt (hr : 0 < r) (hn : C.ε < 0) (h : S.Charged P i false T) :
    0 < C.side i (V.height i)*(r*(Z.q 0).1)^V.height i :=
  mul_pos (side_pos hn h.valid h.member) (pow_pos (mul_pos hr (Z.xp h.toBasic)) _)

lemma travel_pos (hr : 0 < r) (hn : C.ε < 0) (h : S.Charged P i false T) :
    0 < Z.travel C i r := mul_pos (one_div_pos.mpr (pow_pos hr _)) (Z.step_pos hn h)

lemma travel_eq (hr : 0 < r) (hn : C.ε < 0) (h : S.Charged P i false T) :
    Z.travel C i r * (C.side i (V.height i)*(r*(Z.q 0).1)^V.height i) = (Z.q 0).2.1 := by
  have he := Z.xp h.toBasic
  have hu := side_pos hn h.valid h.member
  rw [travel,step,mul_pow]
  field_simp

lemma travel_profile (hr : 0 < r) (hn : C.ε < 0) (h : S.Charged P i false T)
    (ha : 0 < J.a) (c : ℝ) :
    (rise (V.height i) J.key.1 J.key.2 (C.side i (V.height i)) c (Z.travel C i r)
      (Z.launchAt r)).2.2 =
      J.ratio r * (Z.step C i * (c*(Z.q 0).1^J.key.1*(Z.q 0).2.1^J.key.2)) := by
  dsimp only [rise,launchAt]
  rw [zero_add,primitive_zero _ _ _ (Z.tilt hr hn h).ne',Z.travel_eq hr hn h,
    mul_pow,J.product ha,Individual.ratio,Individual.b,travel]
  push_cast
  field_simp

end Spot.Zoom
end FastSector

end STLC3
