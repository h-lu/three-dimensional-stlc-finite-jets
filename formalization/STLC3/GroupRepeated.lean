/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AxialPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

namespace GroupWord
variable (G : GroupWord f κ N) (V : View H) {x y : Fin N} {e : κ}

lemma price_gap (hlt : x < y) (he : G.l x = G.l y) : (G.inBox V).Repeated := by
  refine ⟨x,y,he,?_⟩
  change G.raw.charge ≲ₐ (G.inBox V).pay x 1 ((G.inBox V).Y (G.l x)) -
    (G.inBox V).pay y 1 ((G.inBox V).Y (G.l y))
  rw [G.box_toll V x FlowWord.right_in,G.box_toll V y FlowWord.right_in,neg_sub_neg]
  let D := G.drawn (G.l x)
  change G.raw.charge ≲ₐ f.slotCharge (D.idx y) - f.slotCharge (D.idx x)
  rw [slotCharge,slotCharge,D.toll,D.toll,← mul_sub]
  have hh := scalar_unit tiny (sub_pos.mpr (D.strict_multipliers hlt))
  have ht := hh.mul_left G.raw.charge
  rw [mul_one] at ht
  exact ht

end GroupWord

namespace Node

lemma group_repeated (h : f.Node a I) (g : Fin B) (V : View H) (hb : 2 ≤ B) :
    ((h.group g).inBox V).Repeated := by
  let d : Fin I.length := ⟨0,lt_of_lt_of_le (by decide : 0 < 2) h.size⟩
  obtain ⟨x,hx,hx'⟩ := h.occurs g (show 0 < B by omega) d
  obtain ⟨y,hy,hy'⟩ := h.occurs g (show 1 < B by omega) d
  have hh : x < y := (h.index g).lt_iff_lt.mp
    (show (h.index g x).val < (h.index g y).val by
      apply hx'.2.trans_le
      simpa only [Nat.add_zero] using hy'.1)
  exact (h.group g).price_gap V hh (hx.trans hy.symm)

end Node
end Hierarchy.Family

end STLC3
