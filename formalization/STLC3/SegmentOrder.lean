/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.IntervalLetters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {κ : Type} {n : ℕ} {R : Type} [LinearOrder R] [Zero R] [One R] [ZeroLEOneClass R]

/-- Closed segments in order of traversal. Both ends of a switch
are retained, with fractions one and zero respectively. -/
abbrev Place (n : ℕ) (R : Type) [LinearOrder R] [Zero R] [One R] :=
  Fin n ×ₗ Icc (0:R) 1

def Reduced (l : Fin n → κ) := ∀ i j, i.val+1 = j.val → l i ≠ l j

namespace Place
variable {x y z w : Place n R} {i j k : Fin n} {l : Fin n → κ}

def slot (x : Place n R) : Fin n := (ofLex x).1
def pos (x : Place n R) : R := (ofLex x).2.val
def enter (i : Fin n) : Place n R := toLex (i,⟨0,left_mem_Icc.mpr zero_le_one⟩)
def leave (i : Fin n) : Place n R := toLex (i,⟨1,right_mem_Icc.mpr zero_le_one⟩)
def tag (l : Fin n → κ) (x : Place n R) := l x.slot

def Jump (x y : Place n R) :=
  x.slot.val+1 = y.slot.val ∧ x.pos = 1 ∧ y.pos = 0

omit [ZeroLEOneClass R] in
lemma mem (x : Place n R) : x.pos ∈ Icc (0:R) 1 := (ofLex x).2.property
@[simp] lemma slot_enter (i : Fin n) : (enter (R := R) i).slot = i := rfl
@[simp] lemma slot_leave (i : Fin n) : (leave (R := R) i).slot = i := rfl
@[simp] lemma pos_enter (i : Fin n) : (enter (R := R) i).pos = 0 := rfl
@[simp] lemma pos_leave (i : Fin n) : (leave (R := R) i).pos = 1 := rfl

omit [ZeroLEOneClass R] in
lemma le_iff : x ≤ y ↔ x.slot < y.slot ∨ x.slot = y.slot ∧ x.pos ≤ y.pos :=
  Prod.Lex.le_iff
omit [ZeroLEOneClass R] in
lemma lt_iff : x < y ↔ x.slot < y.slot ∨ x.slot = y.slot ∧ x.pos < y.pos :=
  Prod.Lex.lt_iff
omit [ZeroLEOneClass R] in
lemma mono (h : x ≤ y) : x.slot ≤ y.slot := Prod.Lex.monotone_fst _ _ h
omit [ZeroLEOneClass R] in
lemma pos_le (h : x ≤ y) (e : x.slot = y.slot) : x.pos ≤ y.pos :=
  ((le_iff.mp h).resolve_left (not_lt.mpr e.ge)).2

lemma left (x : Place n R) : enter x.slot ≤ x := le_iff.mpr (.inr ⟨rfl,x.mem.1⟩)
lemma right (x : Place n R) : x ≤ leave x.slot := le_iff.mpr (.inr ⟨rfl,x.mem.2⟩)

omit [ZeroLEOneClass R] in
lemma same (h : z ∈ Icc x y) (e : x.slot = y.slot) : z.slot = x.slot :=
  le_antisymm ((mono h.2).trans_eq e.symm) (mono h.1)

omit [ZeroLEOneClass R] in
lemma eq_of (e : x.slot = y.slot) (p : x.pos = y.pos) : x = y :=
  le_antisymm (le_iff.mpr (.inr ⟨e,p.le⟩)) (le_iff.mpr (.inr ⟨e.symm,p.ge⟩))

lemma step (h : i.val+1 = j.val) :
    Jump (leave (R := R) i) (enter j) := ⟨h,rfl,rfl⟩

omit [ZeroLEOneClass R] in
lemma Jump.lt (h : Jump x y) : x < y :=
  lt_iff.mpr (.inl (show x.slot.val < y.slot.val from h.1.le))

omit [ZeroLEOneClass R] in
lemma Jump.switch (h : Jump x y) (hl : Reduced l) : Switch (tag l) x y := by
  refine ⟨h.lt,hl _ _ h.1,?_⟩
  intro z hx hy
  have ha := h.1
  have hb : x.slot < z.slot := by
    rcases lt_iff.mp hx with he|⟨_,he⟩
    · exact he
    rw [h.2.1] at he
    exact (z.mem.2.not_gt he).elim
  have hc : z.slot < y.slot := by
    rcases lt_iff.mp hy with he|⟨_,he⟩
    · exact he
    rw [h.2.2] at he
    exact (z.mem.1.not_gt he).elim
  omega

lemma jump_of_switch (h : Switch (tag l) x y) : Jump x y := by
  have he : x.slot < y.slot :=
    (mono h.1.le).lt_of_ne fun e => h.2.1 (congrArg l e)
  have hx : x.pos = 1 := by
    refine le_antisymm x.mem.2 (le_of_not_gt fun hl => ?_)
    exact h.2.2 (leave x.slot) (lt_iff.mpr (.inr ⟨rfl,hl⟩)) (lt_iff.mpr (.inl he))
  have hy : y.pos = 0 := by
    refine le_antisymm (le_of_not_gt fun hl => ?_) y.mem.1
    exact h.2.2 (enter y.slot) (lt_iff.mpr (.inl he)) (lt_iff.mpr (.inr ⟨rfl,hl⟩))
  refine ⟨?_,hx,hy⟩
  by_contra hn
  let j : Fin n := ⟨x.slot.val+1,by omega⟩
  have hj : j.val = x.slot.val+1 := rfl
  have h₁ : x.slot < j := by omega
  have h₂ : j < y.slot := by omega
  exact h.2.2 (enter j) (lt_iff.mpr (.inl h₁)) (lt_iff.mpr (.inl h₂))

end Place
end IntervalChain
end STLC3
