/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NodeCycle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Positions IntervalChain
variable {B D n m a : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {t : ℕ}

namespace Node
variable (h : f.Node a I)

open scoped Classical


def positions (g : Fin B) := Finset.univ.filter fun j => (∃ x, j = h.slot g x) ∧ f.Live j

def count (g : Fin B) := (h.positions g).card

def index (g : Fin B) : Fin (h.count g) ↪o Fin n := (h.positions g).orderEmbOfFin rfl

lemma indexed (g : Fin B) : (∃ x, h.index g x = j) ↔ (∃ y, j = h.slot g y) ∧ f.Live j := by
  change j ∈ range (h.index g) ↔ _
  erw [index,Finset.range_orderEmbOfFin,Finset.mem_coe,positions,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]

lemma valid (g : Fin B) (x : Fin (h.count g)) :
    (∃ y, h.index g x = h.slot g y) ∧ f.Live (h.index g x) :=
  (h.indexed g).mp ⟨x,rfl⟩

lemma cell (g : Fin B) (x : Fin (h.count g)) :
    (h.index g x).val ∈ Ico (edge f a (g.val*B)) (edge f a ((g.val+1)*B)) :=
  (h.slot_iff g).mp (h.valid g x).1

lemma label (g : Fin B) (x : Fin (h.count g)) : ∃ y, I.get y = i (h.index g x) := by
  obtain ⟨z,hz⟩ := (h.valid g x).1
  rw [hz]
  exact List.mem_iff_get.mp (h.contains g z)

def group (g : Fin B) : GroupWord f (Fin I.length) (h.count g) where
  r := h.slot g ⟨0,band_pos (Nat.zero_lt_of_lt g.isLt) _⟩
  idx := h.index g
  order := (h.index g).strictMono
  live x := (h.valid g x).2
  gap x y he j hx hy hj := by
    have hm := (h.slot_iff (j := j) g).mpr
      ⟨(h.cell g x).1.trans hx.le,lt_trans hy (h.cell g y).2⟩
    obtain ⟨z,rfl⟩ := (h.indexed g).mpr ⟨hm,hj⟩
    have hl := (h.index g).lt_iff_lt.mp hx
    have hr := (h.index g).lt_iff_lt.mp hy
    omega
  group x z := by
    obtain ⟨y,hy⟩ := (h.valid g x).1
    rw [hy]
    exact h.uniform g y _ z
  letter := I.get
  l x := (h.label g x).choose
  tag x := (h.label g x).choose_spec.symm

lemma occurs (g : Fin B) (ht : t < B) (l : Fin I.length) :
    ∃ x, (h.group g).l x = l ∧
      (h.index g x).val ∈ Ico (edge f a (g.val*B+t)) (edge f a (g.val*B+t+1)) := by
  obtain ⟨j,hy,hj,he,hv⟩ := h.locate g ht (List.get_mem I l)
  obtain ⟨x,rfl⟩ := (h.indexed g).mpr ⟨hy,hj⟩
  exact ⟨x,h.distinct.get_inj_iff.mp (((h.group g).tag x).symm.trans he),hv⟩

end Node
end Hierarchy.Family
end STLC3
