/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ClearTransport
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

variable {d p q e f : R}

lemma Equivalent.negate (h : a ∼ₐ b) : -a ∼ₐ -b := by
  simpa only [neg_one_mul] using h.mul_left (-1)

lemma Equivalent.perturb (h : x ∼ₐ y) (he : z ≪ₐ y) : x+z ∼ₐ y := by
  rw [add_comm]
  exact (he.trans h.lower).equivalent_add.trans h

lemma determinant_lead (ha : a ∼ₐ x) (hb : b ≪ₐ y) (hc : c ≪ₐ x) (hd : d ∼ₐ y) :
    a*d-b*c ∼ₐ x*y := by
  have h : b*c ≪ₐ a*d := by
    rw [mul_comm]
    exact (hc.trans ha.lower).mul (hb.weak.trans hd.lower)
  exact h.equivalent_sub.trans (ha.mul hd)

theorem cramer_approx (ha : a ∼ₐ x) (hb : b ≪ₐ y) (hc : c ≪ₐ x) (hd : d ∼ₐ y)
    (hp : p ∼ₐ e*x) (hq : q ∼ₐ f*y) (hx : x ≠ 0) (hy : y ≠ 0)
    (he : e ≍ₐ 1) (hf : f ≍ₐ 1) :
    ∃ s t, s ∼ₐ -e ∧ t ∼ₐ -f ∧ p+s*a+t*c = 0 ∧ q+s*b+t*d = 0 := by
  have hΔ := determinant_lead ha hb hc hd
  have hn := hΔ.size.ne (mul_ne_zero hx hy)
  have hp' := hp.upper.trans (he.1.bounded _)
  have hq' := hq.upper.trans (hf.1.bounded _)
  have hs : p*d-c*q ∼ₐ e*(x*y) := by
    rw [sub_eq_add_neg,← mul_assoc]
    exact (hp.mul hd).perturb (Faint.neg_left.mpr
      ((hc.mul hq').trans (by simpa only [one_mul,mul_assoc] using he.2.mul_right (x*y))))
  have ht : a*q-p*b ∼ₐ f*(x*y) := by
    rw [sub_eq_add_neg,mul_left_comm f]
    exact (ha.mul hq).perturb (Faint.neg_left.mpr
      ((hp'.mul_faint hb).trans (by simpa only [one_mul,mul_left_comm f] using hf.2.mul_right (x*y))))
  refine ⟨-((p*d-c*q)/(a*d-b*c)),-((a*q-p*b)/(a*d-b*c)),?_,?_,?_,?_⟩
  · simpa only [mul_div_cancel_right₀ _ (mul_ne_zero hx hy)] using (hs.div hΔ).negate
  · simpa only [mul_div_cancel_right₀ _ (mul_ne_zero hx hy)] using (ht.div hΔ).negate
  all_goals
    apply mul_right_cancel₀ hn
    simp only [add_mul,neg_mul,mul_right_comm (_ / _) _ (a*d-b*c),div_mul_cancel₀ _ hn,zero_mul]
    ring

end Scale

end STLC3
