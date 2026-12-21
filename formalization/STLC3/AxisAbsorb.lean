/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AxisMagnitude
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

variable {t h e p q d j r : R}


lemma left_abs (x y : R) : x ≲ₐ |x| + |y| := via (le_add_of_nonneg_right (abs_nonneg _))
lemma right_abs (x y : R) : y ≲ₐ |x| + |y| := via (le_add_of_nonneg_left (abs_nonneg _))

lemma abs_sum (hx : x ≲ₐ z) (hy : y ≲ₐ z) : |x| + |y| ≲ₐ z :=
  (Dominated.abs_left.mpr hx).add (Dominated.abs_left.mpr hy)

lemma abs_product_small (h : x*y ≪ₐ z) : |x| * y ≪ₐ z := by
  intro n
  simpa only [abs_mul,abs_abs] using h n

lemma split_absorb (h : x ≲ₐ |y| + |z|) (hz : z ≪ₐ |x| + |y|) : x ≲ₐ y := by
  have hh := abs_sum h (left_abs y z)
  exact (left_abs x y).trans (Dominated.abs_right.mp
    (hh.absorb (Faint.abs_left.mpr hz)))

/-- In two normalized flow boxes the coupling of the height into the
transverse component vanishes at the origin. The fee only controls
the product of the height error with the radius. -/
lemma compare_axes (hy : y ≲ₐ x) (hh : h ≲ₐ a) (hv : v ≲ₐ |x| + |e|)
    (he : e*r ≪ₐ x) (hr : r ≪ₐ 1)
    (hp : p ≲ₐ 1) (hq : q ≲ₐ r) (hd : d ≲ₐ 1) (hj : 1 ≲ₐ j)
    (ht : x-a = y*p + z*q) (hu : v-h = y*d + z*j) :
    x ≲ₐ |y| + |a| ∧ a ≲ₐ x ∧ z ≲ₐ |x| + |e| := by
  have hZ (t : R) (hx : x ≲ₐ t) (ha : a ≲ₐ t) (he' : e ≲ₐ t) : z ≲ₐ t := by
    have hx' := ((hv.trans (abs_sum hx he')).sub (hh.trans ha)).sub
      ((hy.trans hx).mul_bound hd)
    rw [hu,add_sub_cancel_left] at hx'
    exact (show z ≲ₐ z*j by simpa only [mul_one] using hj.mul_left z).trans hx'
  let L := |x|+|a|
  have hx : x ≲ₐ L := left_abs x a
  have ha : a ≲ₐ L := right_abs x a
  have hz := hZ (|L|+|e|) (hx.trans (left_abs L e)) (ha.trans (left_abs L e)) (right_abs L e)
  have hw := hz.mul hq
  rw [add_mul] at hw
  have hs : z*q ≪ₐ L := hw.take_faint
    (abs_product_small ((same _).mul_small hr)) (abs_product_small (he.trans hx))
  have ha' : a ≲ₐ x := by
    have hb := (left_abs x (z*q)).sub
      (((hy.trans (left_abs x (z*q))).mul_bound hp).add (right_abs _ _))
    rw [← ht,sub_sub_cancel] at hb
    apply split_absorb hb
    rwa [add_comm]
  have hn : x ≲ₐ |y|+|a| := by
    have hw' := ((right_abs y a).add ((left_abs y a).mul_bound hp))
    have hg := hw'.trans (left_abs (|y|+|a|) (z*q))
    have hn := hg.add (right_abs _ _)
    rw [add_assoc,← ht,add_sub_cancel] at hn
    exact split_absorb hn ((hs.trans (abs_sum (same _) ha')).trans (left_abs _ _))
  exact ⟨hn,ha',hZ _ (left_abs x e) (ha'.trans (left_abs x e)) (right_abs x e)⟩

end Scale
end STLC3
