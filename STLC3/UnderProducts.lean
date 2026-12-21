/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.HorizontalBridge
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


namespace Under

omit [IsStrictOrderedRing R] in
lemma above (h : Under x y) : ∃ w, x ≤ w ∧ w ∼ₐ y := by
  obtain ⟨e,he,hl⟩ := h.2
  exact ⟨y+e,hl,by rw [add_comm]; exact he.equivalent_add⟩

lemma nn (h : Under x y) : 0 ≤ y := by
  obtain ⟨w,hw,he⟩ := h.above
  exact le_of_not_gt fun hy => (h.1.trans hw).not_gt (he.neg hy)

lemma pos (h : Under x y) (hx : 0 < x) : 0 < y :=
  h.nn.lt_of_ne fun he => hx.ne' (h.weak.trans (he ▸ same _)).zero

lemma mul (h : Under x y) (k : Under u v) : Under (x*u) (y*v) := by
  obtain ⟨w,hw,he⟩ := h.above
  obtain ⟨z,hz,hf⟩ := k.above
  have hh := h.1.trans hw
  exact (of_le (mul_nonneg h.1 k.1) (mul_le_mul hw hz k.1 hh)).trans
    (of_equiv (mul_nonneg hh (k.1.trans hz)) (he.mul hf))

lemma add (h : Under x y) (k : Under u v) : Under (x+u) (y+v) :=
  ⟨add_nonneg h.1 k.1,(h.2.scale (first h.nn k.nn)).add (k.2.scale (last h.nn k.nn))⟩

lemma mul_left (h : Under x y) (ha : 0 ≤ a) : Under (a*x) (a*y) := (of_le ha le_rfl).mul h
lemma mul_right (h : Under x y) (ha : 0 ≤ a) : Under (x*a) (y*a) := h.mul (of_le ha le_rfl)

lemma pow (h : Under x y) (n : ℕ) : Under (x^n) (y^n) := by
  obtain ⟨w,hw,he⟩ := h.above
  exact (of_le (pow_nonneg h.1 _) (pow_le_pow_left₀ h.1 hw _)).trans
    (of_equiv (pow_nonneg (h.1.trans hw) _) (he.pow n))

lemma inv (h : Under x y) (hx : 0 < x) : Under y⁻¹ x⁻¹ := by
  obtain ⟨w,hw,he⟩ := h.above
  exact (of_equiv (inv_nonneg.mpr h.nn) he.symm.inv).trans
    (of_le (inv_nonneg.mpr (h.1.trans hw)) (by simpa only [one_div] using one_div_le_one_div_of_le hx hw))

lemma div (h : Under x y) (k : Under u v) (hu : 0 < u) : Under (x/v) (y/u) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (k.inv hu)

lemma strict_gap (h : Under (2*x) y) (hx : 0 < x) : ¬ x ∼ₐ y := by
  intro he
  exact ((h.equiv (of_le (he.symm.pos hx).le
    ((le_of_not_gt fun hh => he.not_double hx hh.le)))).trans he.symm).symm.not_double hx le_rfl

end Under
end Scale

end STLC3
