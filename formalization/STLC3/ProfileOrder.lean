/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlackOrder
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

open Monom
variable {Ω : Set (Label m × Bool)} {d : Label m × Bool} {e : ℕ × ℕ} {S : Spot}

namespace Pattern
variable (P : Pattern C)

variable {D E : Spot}


lemma positive_form (h : S.Basic) (hn : P.key ≠ 0) (ha : 0 ≤ P.a) :
    P.G S = S.x^(P.key.1-V.cap)*S.y^P.b := by
  rw [a,ite_eq_right hn] at ha
  have hh : V.cap ≤ P.key.1 := by omega
  rw [G,ite_eq_right hn,val,pow_sub₀ _ h.xp.ne' hh,b,div_eq_mul_inv,mul_right_comm]

lemma negative_form (h : S.Basic) (hn : P.key ≠ 0) (ha : P.a ≤ 0) :
    P.G S = S.y^P.b/S.x^(V.cap-P.key.1) := by
  rw [a,ite_eq_right hn] at ha
  have hh : P.key.1 ≤ V.cap := by omega
  rw [G,ite_eq_right hn,val,b]
  conv_lhs => rw [← Nat.sub_add_cancel hh,pow_add]
  have hx := h.xp.ne'
  field_simp

lemma rising (h : S.Basic) (hd : D.Basic) (ha : 0 ≤ P.a)
    (hx : S.x ≲ₐ D.x) (hy : S.y ≲ₐ D.y) : P.G S ≲ₐ P.G D := by
  by_cases hn : P.key = 0
  · simp only [G,hn,ite_true,same]
  rw [P.positive_form h hn ha,P.positive_form hd hn ha]
  exact (hx.pow _).mul (hy.pow _)

lemma falling (h : S.Basic) (hd : D.Basic) (ha : P.a ≤ 0)
    (hx : D.x ≲ₐ S.x) (hy : S.y ≲ₐ D.y) : P.G S ≲ₐ P.G D := by
  by_cases hn : P.key = 0
  · simp only [G,hn,ite_true,same]
  rw [P.negative_form h hn ha,P.negative_form hd hn ha]
  exact ((hy.pow _).right _).trans
    ((hx.pow _).divisor_swap (pow_ne_zero _ hd.xp.ne') (pow_ne_zero _ h.xp.ne') _)

lemma level (h : S.Basic) (hd : D.Basic) (hx : S.x ∼ₐ D.x) (hy : S.y ≲ₐ D.y) :
    P.G S ≲ₐ P.G D := by
  rcases le_total 0 P.a with ha|ha
  · exact P.rising h hd ha hx.upper hy
  exact P.falling h hd ha hx.lower hy

lemma compare (hx : S.x ∼ₐ D.x) (hy : S.y ∼ₐ D.y) : P.G S ∼ₐ P.G D := by
  rw [G,G]
  split
  · exact equivalent_self _
  exact ((hx.pow _).mul (hy.pow _)).div (hx.pow _)

lemma unit_down (C : Lens V) (h : S.Basic) (hd : D.Basic) (j : Label m)
    (hx : D.x ≲ₐ S.x) (hy : S.y ≲ₐ D.y) : C.l₀ j S ≲ₐ C.l₀ j D := by
  rw [C.l_eq,C.l_eq]
  exact ((hy.right _).trans
    ((hx.pow _).divisor_swap (pow_ne_zero _ hd.xp.ne') (pow_ne_zero _ h.xp.ne') _)).right _

end Pattern
end FastSector

end STLC3
