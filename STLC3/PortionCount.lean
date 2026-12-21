/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PortionOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
open Place
variable {κ : Type} {n k : ℕ} {i j : Fin n} {l : Fin n → κ} {r : κ}

/-- A discrete block, from the start of one reference letter to
the start of a later occurrence. -/
def Cycle (l : Fin n → κ) (r : κ) (i j : Fin n) :=
  l i = r ∧ l j = r ∧ ∀ a, ∃ t ∈ Ico i j, l t = a

lemma Cycle.spans (l : Fin n → κ) (r : κ) : Spans (Cycle l r) := by
  rintro a b c d _ h₁ h₂ ⟨he,_,h⟩ ⟨_,hf,_⟩
  refine ⟨he,hf,fun i => ?_⟩
  obtain ⟨t,ht,ht'⟩ := h i
  exact ⟨t,⟨ht.1,ht.2.trans_le (h₁.trans h₂)⟩,ht'⟩

variable {R : Type} [LinearOrder R] [Zero R] [One R] [ZeroLEOneClass R]

lemma enter_mono : Monotone (enter (n := n) (R := R)) := by
  intro a b hab
  rcases hab.eq_or_lt with rfl|h
  · exact le_rfl
  exact Place.le_iff.mpr (.inl h)

lemma Cycle.contains (h : Cycle l r i j) (hl : Reduced l) :
    Contains (tag (R := R) l) r (enter i) (enter j) := by
  refine ⟨h.1,h.2.1,fun a => ?_⟩
  obtain ⟨t,ht,he⟩ := h.2.2 a
  have ht' := ht.2
  let u : Fin n := ⟨t.val+1,by omega⟩
  have hu : t.val+1 = u.val := rfl
  have h₁ : enter (R := R) i ≤ leave t :=
    (enter_mono ht.1).trans (Place.right (enter t))
  have h₂ : enter (R := R) u ≤ enter j := enter_mono (by omega)
  have hj := (Place.step (R := R) hu).switch hl
  exact ⟨_,⟨h₁,hj.1.le.trans h₂⟩,_,⟨h₁.trans hj.1.le,h₂⟩,hj,.inl he⟩

lemma Blocks.positions (h : Blocks univ k (Cycle l r)) (hl : Reduced l) :
    Blocks univ k (Contains (tag (R := R) l) r) := by
  obtain ⟨W,_,hw⟩ := h
  exact ⟨⟨fun a => enter (W.a a),fun b => enter (W.b b),
    fun _ hi => enter_mono (W.le _ hi),
    fun _ _ hi hj => enter_mono (W.gap _ _ hi hj)⟩,
    fun _ _ => ⟨trivial,trivial⟩,fun _ hi => (hw _ hi).contains hl⟩

end IntervalChain

namespace Transport
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip
open IntervalChain IntervalChain.Place Slot Times

namespace Portion

theorem clean_count (k m : ℕ) : ∃ N : ℕ, 0 < N ∧
    ∀ {κ : Type} [Fintype κ] {n : ℕ} (B : Portion κ n), Fintype.card κ = k →
      B.Geometry m → B.Budget → B.Marks → B.Clean →
      ¬ Blocks univ N (Cycle B.l B.E) := by
  obtain ⟨N,hn,h⟩ := Tape.adjusted_count k m
  refine ⟨N,hn,?_⟩
  intro κ _ n B hk hg hb hm hc hw
  obtain ⟨H⟩ := hg.profile
  obtain ⟨f,hf⟩ := H.adjusted_tape (hw.choose.a 0) hb hm hc
  exact h H.tape f hk hf H.ribbon (hw.positions hg.reduced)

end Portion
end Transport
end STLC3
