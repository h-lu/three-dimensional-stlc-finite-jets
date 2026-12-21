/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.IntegratedShift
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

/-- Positions of disjoint intervals. Touching endpoints are allowed. -/
structure Series (ι : Type) [LinearOrder ι] (n : ℕ) where
  a : ℕ → ι
  b : ℕ → ι
  le : ∀ i < n, a i ≤ b i
  gap : ∀ i j, i < j → j < n → b i ≤ a j

namespace Series
variable (W : Series ι n)

def Inside (W : Series ι n) (s : Set ι) : Prop :=
  ∀ i < n, W.a i ∈ s ∧ W.b i ∈ s

lemma left (h : i ≤ j) (hj : j < n) : W.a i ≤ W.a j := by
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  exact (W.le _ (h.trans hj)).trans (W.gap _ _ h hj)

lemma right (h : i ≤ j) (hj : j < n) : W.b i ≤ W.b j := by
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  exact (W.gap _ _ h hj).trans (W.le _ hj)

def portion (p m : ℕ) (hp : p+m ≤ n) : Series ι m where
  a i := W.a (p+i)
  b i := W.b (p+i)
  le _ hi := W.le _ (by omega)
  gap _ _ hi hj := W.gap _ _ (by omega) (by omega)

variable (Y : Series ι (n*m))

lemma last_lt (hm : 0 < m) (hi : i < n) : i*m + (m-1) < n*m := by
  have h := Nat.mul_le_mul_right m hi
  rw [Nat.succ_mul] at h
  omega

def group (hm : 0 < m) : Series ι n where
  a i := Y.a (i*m)
  b i := Y.b (i*m + (m-1))
  le i hi := (Y.left (Nat.le_add_right _ _) (last_lt hm hi)).trans (Y.le _ (last_lt hm hi))
  gap i j h hj := by
    apply Y.gap
    · have hh := Nat.mul_le_mul_right m h
      rw [Nat.succ_mul] at hh
      omega
    exact Nat.mul_lt_mul_of_pos_right hj hm

lemma group_inside (hm : 0 < m) (hy : Y.Inside s) : (Y.group hm).Inside s := fun i hi =>
  ⟨(hy (i*m) (Nat.mul_lt_mul_of_pos_right hi hm)).1,(hy _ (last_lt hm hi)).2⟩

end Series

/-- In any n ordered intervals, at least one has property P. -/
def Hits (s : Set ι) (n : ℕ) (P : ι → ι → Prop) :=
  ∀ W : Series ι n, W.Inside s → ∃ i < n, P (W.a i) (W.b i)

lemma Hits.one (h : ∀ u ∈ s, ∀ v ∈ s, u ≤ v → P u v) : Hits s 1 P :=
  fun W hw => ⟨0,one_pos,h _ (hw _ one_pos).1 _ (hw _ one_pos).2 (W.le _ one_pos)⟩

lemma Hits.comp (hp : Hits s n P) (hm : 0 < m)
    (hq : ∀ u ∈ s, ∀ v ∈ s, u ≤ v → P u v → Hits (Icc u v) m Q) :
    Hits s (n*m) Q := by
  intro W hw
  obtain ⟨i,hi,he⟩ := hp (W.group hm) (W.group_inside hm hw)
  obtain ⟨h₁,h₂⟩ := W.group_inside hm hw i hi
  have ht := hq _ h₁ _ h₂ ((W.group hm).le i hi) he
  have hl := Nat.mul_le_mul_right m hi
  rw [Nat.succ_mul] at hl
  have hlast := Series.last_lt hm hi
  have hv : (W.portion (i*m) m hl).Inside (Icc ((W.group hm).a i) ((W.group hm).b i)) := by
    intro j hj
    have ha := W.left (Nat.le_add_right (i*m) j) (by omega)
    have hb := W.right (i := i*m+j) (by omega) hlast
    have hc := W.le (i*m+j) (by omega)
    exact ⟨⟨ha,hc.trans hb⟩,⟨ha.trans hc,hb⟩⟩
  obtain ⟨j,hj,h⟩ := ht _ hv
  exact ⟨i*m+j,by omega,h⟩

end IntervalChain
end STLC3
