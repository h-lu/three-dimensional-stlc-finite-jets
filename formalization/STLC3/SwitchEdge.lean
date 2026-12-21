/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SwitchBracket
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip
open IntervalChain IntervalChain.Place Slot Times

namespace Portion
variable {κ : Type} {n m : ℕ} {B : Portion κ n} {i j k : Fin n} {r : κ}
    {x y z : Place n (Value tiny)} {s t u v L : ℝ}


def second (B : Portion κ n) (i : Fin n) (v : ℝ) :=
  (B.site i v).b (B.active i v)
def lo (B : Portion κ n) (i j : Fin n) :=
  min (B.speed i 1) (B.speed j 0) / B.speed i 1
def hi (B : Portion κ n) (i j : Fin n) :=
  min (B.speed i 1) (B.speed j 0) / B.speed j 0
def turn (B : Portion κ n) (i j : Fin n) :=
  B.hi i j * B.second j 0 - B.lo i j * B.second i 1
def costly (B : Portion κ n) (i j : Fin n) :=
  1 ≲ₐ along tiny (B.d (B.l i))*B.lo i j ∨
    1 ≲ₐ along tiny (B.d (B.l j))*B.hi i j

structure Edge (B : Portion κ n) (i j : Fin n) : Prop where
  step : i.val+1 = j.val
  matched : ∀ᶠ s in tiny, (B.site i 1).B s = (B.site j 0).B s
  valid : (B.site i 1).Well
  left : 0 < B.speed i 1
  right : 0 < B.speed j 0
  small : B.speed i 1 ≲ₐ 1
  small' : B.speed j 0 ≲ₐ 1
  second : B.second i 1 ≲ₐ 1
  second' : B.second j 0 ≲ₐ 1
  weight : along tiny B.w ≲ₐ 1

lemma Geometry.edge (h : B.Geometry m) (he : i.val+1 = j.val) :
    B.Edge i j := by
  have hu := h.bounds i (right_mem_Icc.mpr zero_le_one)
  have hv := h.bounds j (left_mem_Icc.mpr zero_le_one)
  exact ⟨he,h.matched he,hu.well,hu.positive,hv.positive,hu.letter.first,hv.letter.first,
    hu.letter.second,hv.letter.second,hu.weight⟩

namespace Edge
variable (h : B.Edge i j)
include h

lemma minimum : 0 < min (B.speed i 1) (B.speed j 0) := lt_min h.left h.right

lemma lo : B.lo i j ≲ₐ 1 :=
  below (div_pos h.minimum h.left).le ((div_le_one h.left).mpr (min_le_left ..))

lemma hi : B.hi i j ≲ₐ 1 :=
  below (div_pos h.minimum h.right).le ((div_le_one h.right).mpr (min_le_right ..))

lemma turn : B.turn i j ≲ₐ 1 :=
  (h.hi.mul_bound h.second').sub (h.lo.mul_bound h.second)

lemma balanced : B.lo i j * B.speed i 1 = B.hi i j * B.speed j 0 := by
  rw [Portion.lo,Portion.hi,div_mul_cancel₀ _ h.left.ne',div_mul_cancel₀ _ h.right.ne']

lemma plane : ∀ᶠ s in tiny, ∃ t : ℝ,
    Scale.repr (B.turn i j) s • ((B.site i 1).B s).J +
      Scale.repr (B.lo i j) s • (B.active i 1 s).v +
      -(Scale.repr (B.hi i j) s) • (B.active j 0 s).v = t • B.F.point 0 1 := by
  have ha : ∀ᶠ s in tiny, Scale.repr (B.lo i j) s * ((B.site i 1).B s).a (B.active i 1 s) =
      Scale.repr (B.hi i j) s * ((B.site j 0).B s).a (B.active j 0 s) := by
    rw [← along_eq,along_mul,along_mul,along_repr,along_repr]
    exact h.balanced
  have hb : ∀ᶠ s in tiny, Scale.repr (B.turn i j) s =
      Scale.repr (B.hi i j) s * ((B.site j 0).B s).b (B.active j 0 s) -
      Scale.repr (B.lo i j) s * ((B.site i 1).B s).b (B.active i 1 s) := by
    rw [← along_eq,along_sub,along_mul,along_mul,along_repr,along_repr,along_repr]
    rfl
  filter_upwards [ha,hb,h.valid,h.matched] with s hs ht hu he
  rw [← he] at hs ht
  use Scale.repr (B.lo i j) s * ((B.site i 1).B s).c (B.active i 1 s) -
    Scale.repr (B.hi i j) s * ((B.site i 1).B s).c (B.active j 0 s)
  change _ = _ • ((B.site i 1).B s).e
  rw [hu.decomp (B.active i 1 s),hu.decomp (B.active j 0 s),ht,
    neg_smul,smul_add,smul_add,smul_add,smul_add,smul_smul,hs]
  module

end Edge
end Portion
end Transport
end STLC3
