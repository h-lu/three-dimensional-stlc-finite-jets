/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.IntervalSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {ι : Type} [LinearOrder ι] {u v w : ι} {s : Set ι} {n m i j : ℕ}
    {P Q : ι → ι → Prop}


def Blocks (s : Set ι) (n : ℕ) (P : ι → ι → Prop) :=
  ∃ W : Series ι n, W.Inside s ∧ ∀ i < n, P (W.a i) (W.b i)

namespace Blocks

lemma mono {t : Set ι} (h : Blocks s n P) (hs : s ⊆ t)
    (hp : ∀ a ∈ s, ∀ b ∈ s, a ≤ b → P a b → Q a b) : Blocks t n Q := by
  obtain ⟨W,hw,h⟩ := h
  exact ⟨W,fun i hi => ⟨hs (hw i hi).1,hs (hw i hi).2⟩,
    fun i hi => hp _ (hw i hi).1 _ (hw i hi).2 (W.le i hi) (h i hi)⟩

lemma subset {t : Set ι} (h : Blocks s n P) (hs : s ⊆ t) : Blocks t n P :=
  h.mono hs fun _ _ _ _ _ h => h

lemma portion (h : Blocks s n P) (hm : m ≤ n) : Blocks s m P := by
  obtain ⟨W,hw,h⟩ := h
  exact ⟨W.portion 0 m (by omega),fun i hi => hw _ (by omega),fun i hi => h _ (by omega)⟩

lemma cons (h : Blocks (Icc v w) n P) (huv : u ≤ v) (hvw : v ≤ w) (hp : P u v) :
    Blocks (Icc u w) (n+1) P := by
  obtain ⟨W,hw,h⟩ := h
  let Y : Series ι (n+1) :=
    { a := fun i => Nat.casesOn i u W.a
      b := fun i => Nat.casesOn i v W.b
      le := by
        intro i hi
        cases i with
        | zero => exact huv
        | succ i => exact W.le i (by omega)
      gap := by
        intro i j hij hj
        cases j with
        | zero => omega
        | succ j =>
          cases i with
          | zero => exact (hw j (by omega)).1.1
          | succ i => exact W.gap i j (by omega) (by omega) }
  refine ⟨Y,?_,?_⟩
  · intro i hi
    cases i with
    | zero => exact ⟨left_mem_Icc.mpr (huv.trans hvw),⟨huv,hvw⟩⟩
    | succ i =>
      have hs := Icc_subset_Icc huv (le_refl w)
      exact ⟨hs (hw i (by omega)).1,hs (hw i (by omega)).2⟩
  intro i hi
  cases i with
  | zero => exact hp
  | succ i => exact h i (by omega)

lemma snoc (h : Blocks (Icc u v) n P) (huv : u ≤ v) (hvw : v ≤ w) (hp : P v w) :
    Blocks (Icc u w) (n+1) P := by
  classical
  obtain ⟨W,hw,h⟩ := h
  let Y : Series ι (n+1) :=
    { a := fun i => if i < n then W.a i else v
      b := fun i => if i < n then W.b i else w
      le := by
        intro i hi
        split
        · exact W.le _ ‹_›
        · exact hvw
      gap := by
        intro i j hij hj
        have hi : i < n := by omega
        rw [ite_eq_left hi]
        split
        · exact W.gap _ _ hij ‹_›
        · exact (hw i hi).2.2 }
  refine ⟨Y,?_,?_⟩
  · intro i hi
    change (if i < n then W.a i else v) ∈ _ ∧ (if i < n then W.b i else w) ∈ _
    split
    · have hs := Icc_subset_Icc (le_refl u) hvw
      exact ⟨hs (hw i ‹_›).1,hs (hw i ‹_›).2⟩
    · exact ⟨⟨huv,hvw⟩,right_mem_Icc.mpr (huv.trans hvw)⟩
  intro i hi
  change P (if i < n then W.a i else v) (if i < n then W.b i else w)
  split
  · exact h i ‹_›
  · exact hp

lemma break_at (h : Blocks (Icc u w) (n+m) P) (hn : 0 < n) :
    ∃ v ∈ Icc u w, Blocks (Icc u v) n P ∧ Blocks (Icc v w) m P := by
  obtain ⟨W,hw,h⟩ := h
  have hi : n-1 < n+m := by omega
  refine ⟨W.b (n-1),(hw _ hi).2,⟨W.portion 0 n (by omega),?_,fun _ _ => h _ (by omega)⟩,
    W.portion n m le_rfl,?_,fun _ _ => h _ (by omega)⟩
  · intro i hi'
    have hx := W.right (i := 0+i) (by omega) hi
    exact ⟨⟨(hw _ (by omega)).1.1,(W.le _ (by omega)).trans hx⟩,
      ⟨(hw _ (by omega)).2.1,hx⟩⟩
  intro i hi'
  have hx := W.gap (n-1) (n+i) (by omega) (by omega)
  exact ⟨⟨hx,(hw _ (by omega)).1.2⟩,
    ⟨hx.trans (W.le _ (by omega)),(hw _ (by omega)).2.2⟩⟩

lemma hit (h : Blocks s (n*m) P) (hm : 0 < m) (hh : Hits s n Q) :
    ∃ a ∈ s, ∃ b ∈ s, a ≤ b ∧ Q a b ∧ Blocks (Icc a b) m P := by
  obtain ⟨W,hw,h⟩ := h
  obtain ⟨i,hi,he⟩ := hh (W.group hm) (W.group_inside hm hw)
  obtain ⟨ha,hb⟩ := W.group_inside hm hw i hi
  have hl := Nat.mul_le_mul_right m hi
  rw [Nat.succ_mul] at hl
  refine ⟨_,ha,_,hb,(W.group hm).le i hi,he,W.portion (i*m) m hl,?_,
    fun _ _ => h _ (by omega)⟩
  intro j hj
  have ha' := W.left (Nat.le_add_right (i*m) j) (by omega)
  have hb' := W.right (i := i*m+j) (by omega) (Series.last_lt hm hi)
  have hc := W.le (i*m+j) (by omega)
  exact ⟨⟨ha',hc.trans hb'⟩,⟨ha'.trans hc,hb'⟩⟩

end Blocks
end IntervalChain
end STLC3
