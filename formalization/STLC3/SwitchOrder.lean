/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UltraNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Scale
variable {Ω : Type} {U : Ultrafilter Ω} {a b p u v ξ : Value U}

/-- Scaled signed contribution of the pair of duration variations. -/
def reward (a b p : Value U) := -((min a b)^2/(a*b)*p)

lemma fraction_unit (ha : 0 < a) (hb : 0 < b) :
    (min a b)^2/(a*b) ≲ₐ 1 := by
  apply below (div_nonneg (sq_nonneg _) (mul_pos ha hb).le)
  rw [div_le_one (mul_pos ha hb),sq]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min ha.le hb.le) ha.le

lemma positive_close (h : u-v ≪ₐ v) (hv : 0 < v) : 0 < u := by
  have hh := h.lt hv
  linarith [neg_le_abs (u-v)]

lemma strict_order (ha : 0 < a) (hb : 0 < b)
    (h : p - a*b*(v-u) ≲ₐ ξ)
    (hp : 0 < reward a b p) (hξ : ξ ≪ₐ reward a b p) :
    v < u ∧ ξ ≪ₐ a^2*(u-v) ∧ ξ ≪ₐ b^2*(u-v) := by
  have he := ((fraction_unit ha hb).unit_mul h).faint hξ
  have hid : (min a b)^2*(u-v)-reward a b p =
      (min a b)^2/(a*b)*(p-a*b*(v-u)) := by
    rw [reward]
    field_simp
    ring
  rw [← hid] at he
  have hd := positive_close he hp
  have ht := pos_of_mul_pos_right hd (sq_nonneg _)
  have hs := hξ.trans he.close.2
  have hm := le_min ha.le hb.le
  have step (x : Value U) (hx : min a b ≤ x) : ξ ≪ₐ x^2*(u-v) :=
    hs.trans (below hd.le
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm hx _) ht.le))
  exact ⟨sub_pos.mp ht,step _ (min_le_left ..),step _ (min_le_right ..)⟩

lemma weak_order (ha : 0 < a) (hb : 0 < b) (ha' : 1 ≲ₐ a) (hb' : 1 ≲ₐ b)
    (h : p - a*b*(v-u) ≲ₐ ξ) (hp : max p 0 ≲ₐ ξ) : max (v-u) 0 ≲ₐ ξ := by
  have he : 1 ≲ₐ a*b := by simpa using ha'.mul hb'
  have hf := he.mul_right (max (v-u) 0)
  rw [one_mul] at hf
  apply hf.trans
  rcases le_total (v-u) 0 with ht|ht
  · rw [max_eq_right ht,mul_zero]
    exact no_size _
  rw [max_eq_left ht]
  apply Dominated.trans _ (hp.add (Dominated.abs_left.mpr h))
  apply below (mul_nonneg (mul_pos ha hb).le ht)
  linarith [le_max_left p 0,neg_le_abs (p-a*b*(v-u))]

end Scale
end STLC3
