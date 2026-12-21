/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ActiveAdjacent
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


variable {P : Pattern C} {S D : Spot}

namespace Pattern
open Monom

def density (P : Pattern C) (S : Spot) : Value tiny :=
  if P.key = 0 then 0 else S.x^P.key.1*S.y^(P.b-1)/S.x^V.cap

lemma dense (ha : P.Quiet) (hv : P.Valid) (S : Spot) : P.G S = P.density S*S.y := by
  by_cases he : P.key = 0
  · simp only [G,density,he,ite_true,zero_mul]
  rw [G,density,ite_eq_right he,ite_eq_right he,div_mul_eq_mul_div,mul_assoc,
    ← pow_succ,Nat.sub_add_cancel (ha.degree hv he)]
  rfl

lemma density_bound (P : Pattern C) (hs : S.Basic) (hd : D.Basic)
    (hx : S.x ≍ₐ D.x) (hy : S.y ≲ₐ D.y) : P.density S ≲ₐ P.density D := by
  rw [density,density]
  split
  · exact same _
  exact (((hx.1.pow _).mul (hy.pow _)).right _).trans
    ((hx.2.pow _).divisor_swap (pow_ne_zero _ hd.xp.ne') (pow_ne_zero _ hs.xp.ne') _)

def feeRatio (C : Lens V) (i : Label m) (T : Value tiny) (S : Spot) :=
  T / S.x^V.height i / scalar tiny |C.side i (V.height i)|

lemma fee_ratio (C : Lens V) (i : Label m) (T : Value tiny) (S : Spot) :
    T*C.l₀ i S = feeRatio C i T S * S.y := by
  rw [C.l_eq,feeRatio]
  simp only [div_eq_mul_inv]
  ring

lemma fee_compare (C : Lens V) (i : Label m) (T : Value tiny) (hx : S.x ∼ₐ D.x) :
    feeRatio C i T S ∼ₐ feeRatio C i T D :=
  ((equivalent_self T).div (hx.pow _)).div (equivalent_self _)

lemma decrease (ha : P.Quiet) (hv : P.Valid) (hs : S.Basic) (hd : D.Basic)
    (hx : S.x ∼ₐ D.x) (hy : S.y ≲ₐ D.y) (hg : P.G D ≪ₐ T*C.l₀ i D) :
    P.G S ≪ₐ T*C.l₀ i S := by
  rw [dense ha hv,fee_ratio] at hg ⊢
  exact ((P.density_bound hs hd hx.size hy).faint
    ((hg.cancel hd.yp.ne').trans (fee_compare C i T hx).lower)).mul_right _

lemma increase (ha : P.Quiet) (hv : P.Valid) (hs : S.Basic) (hd : D.Basic)
    (hx : S.x ∼ₐ D.x) (hy : S.y ≲ₐ D.y) (hg : T*C.l₀ i S ≪ₐ P.G S) :
    T*C.l₀ i D ≪ₐ P.G D := by
  rw [dense ha hv,fee_ratio] at hg ⊢
  exact ((fee_compare C i T hx).lower.faint
    ((hg.cancel hs.yp.ne').trans (P.density_bound hs hd hx.size hy))).mul_right _

end Pattern
end FastSector

end STLC3
