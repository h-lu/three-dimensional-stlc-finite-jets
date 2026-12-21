/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VerticalBracket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
variable {R : Type} [_root_.Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y z u v w a b c : R}

variable {d p q : R}

lemma cramer_vertical (ha : a ≍ₐ x) (hb : b ≲ₐ y) (hc : c ≪ₐ x)
    (hd : d ∼ₐ y) (hp : p ≪ₐ x) (hq : q ∼ₐ y)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ s t, s ≪ₐ 1 ∧ t ∼ₐ -1 ∧ s*a+p+t*c = 0 ∧ s*b+q+t*d = 0 := by
  have hu := (ha.2.mul hd.lower)
  have hΔ : a*d-b*c ∼ₐ a*d := Faint.equivalent_sub (by
    rw [mul_comm]; exact (hc.mul hb).trans hu)
  have hn := hΔ.size.ne (mul_ne_zero (ha.ne hx) (hd.size.ne hy))
  have hf := hu.trans hΔ.lower
  have hs := ((hp.mul hd.upper).sub (hc.mul hq.upper)).trans hf
  have ht : a*q-p*b ∼ₐ a*d := by
    rw [sub_eq_add_neg]
    exact ((hq.trans hd.symm).mul_left _).perturb (Faint.neg_left.mpr ((hp.mul hb).trans hu))
  refine ⟨-((p*d-c*q)/(a*d-b*c)),-((a*q-p*b)/(a*d-b*c)),?_,?_,?_,?_⟩
  · exact Faint.neg_left.mpr (Faint.div (by rw [one_mul]; exact hs) hn)
  · simpa only [div_self hn] using ((ht.trans hΔ.symm).div (equivalent_self (a*d-b*c))).negate
  all_goals
    apply mul_right_cancel₀ hn
    simp only [add_mul,neg_mul,mul_right_comm (_ / _) _ (a*d-b*c),div_mul_cancel₀ _ hn,zero_mul]
    ring

end Scale

end STLC3
