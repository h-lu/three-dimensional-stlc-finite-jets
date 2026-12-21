/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SortLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
variable {𝕂 : Type} [_root_.Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
    {x y z u v a b c d : 𝕂}

lemma Under.twice (h : Under x y) : x ≤ 2*y := by
  obtain ⟨e,he,hu⟩ := h.2
  have hv := he.le
  rw [abs_of_nonneg h.nn] at hv
  linarith [le_abs_self e]

lemma Under.powers (h : Under x y) (hx : x ≤ 1) {p q m : ℕ} (hp : m ≤ p) (hq : p ≤ q) :
    Under (x^q*y^m) (y^p*x^m) := by
  have ht := Under.of_le (pow_nonneg h.1 _) (pow_le_pow_of_le_one h.1 hx hq)
  apply (ht.mul_right (pow_nonneg h.nn m)).trans
  have he := (h.pow (p-m)).mul_right (mul_nonneg (pow_nonneg h.1 m) (pow_nonneg h.nn m))
  convert he using 1
  · rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hp]
  rw [mul_comm (x^m) (y^m),← mul_assoc,← pow_add,Nat.sub_add_cancel hp]

end Scale

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

namespace Spot.Basic
variable (h : S.Basic) (hd : D.Basic) (hn : P.key ≠ 0) (hx : Under D.x S.x)
    (hy : S.y ∼ₐ D.y)
include h hd hn hx hy

lemma g_left (ha : 0 ≤ P.a) : Under (P.G D) (P.G S) := by
  rw [P.positive_form h hn ha,P.positive_form hd hn ha]
  exact (hx.pow _).mul ((Under.of_equiv hd.yp.le hy.symm).pow _)

lemma g_right (ha : P.a ≤ 0) : Under (P.G S) (P.G D) := by
  rw [P.negative_form h hn ha,P.negative_form hd hn ha]
  exact ((Under.of_equiv h.yp.le hy).pow _).div (hx.pow _) (pow_pos hd.xp _)

end Spot.Basic
end FastSector

end STLC3
