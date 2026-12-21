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
variable {Ω : Type} {U : Ultrafilter Ω} {a b c M N T : Value U}

def Spread (T M a b : Value U) :=
  b-a ≲ₐ T*|a|+M

namespace Spread

lemma join (ht : T ≪ₐ 1) (hn : 0 ≤ T) (hm : 0 ≤ M)
    (h : Spread T M a b) (g : Spread T M b c) : Spread T M a c := by
  have hh := mul_nonneg hn (abs_nonneg a)
  have hx := Scale.first hh hm
  have hd := ht.weak.unit_mul (show b-a ≲ₐ T*|a|+M from h)
  have ha : T*a ≲ₐ T*|a|+M :=
    (show T*a ≲ₐ T*|a| by simp [Dominated,abs_mul]; exact ⟨1,by simp⟩).trans hx
  have hb := hd.add ha
  rw [mul_sub,sub_add_cancel] at hb
  have he := (show c-b ≲ₐ T*|b|+M from g).take hb.mul_abs (Scale.last hh hm)
  simpa only [Spread,sub_add_sub_cancel] using he.add (show b-a ≲ₐ T*|a|+M from h)

lemma symm (ht : T ≪ₐ 1) (hn : 0 ≤ T) (hm : 0 ≤ M) (h : Spread T M a b) :
    Spread T M b a := by
  have ha : T*|a| ≤ T*|b|+T*|a-b| := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hn
    rw [add_comm]
    simpa only [sub_add_cancel] using abs_add_le (a-b) b
  have hg : a-b ≲ₐ T*|a|+M := by rw [← neg_sub,Dominated.neg_left]; exact h
  have hl : a-b ≲ₐ T*|b|+M + T*|a-b| := by
    rw [add_right_comm]
    exact hg.trans (below (add_nonneg (mul_nonneg hn (abs_nonneg a)) hm)
      (add_le_add_left ha _))
  exact hl.absorb (Faint.abs_right.mp (ht.bounded _))

lemma enlarge (ht : 0 ≤ T) (hm : 0 ≤ N) (he : M ≲ₐ N) (h : Spread T M a b) :
    Spread T N a b := by
  have hg := mul_nonneg ht (abs_nonneg a)
  exact (show b-a ≲ₐ T*|a|+M from h).take (Scale.first hg hm)
    (he.trans (Scale.last hg hm))

end Spread
end Scale
end STLC3
