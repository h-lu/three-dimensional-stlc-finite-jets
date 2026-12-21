/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NodeMark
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


def edge (f : Family B D F i X univ K) (a t : ℕ) :=
  a + t * (f.depth.val+1) * stride B f.depth.val

lemma edge_mono (f : Family B D F i X univ K) (a : ℕ) : Monotone (edge f a) :=
  fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)) _

lemma edge_group (f : Family B D F i X univ K) (a t : ℕ) :
    edge f a (t*B) = a+t * band B f.depth.val := by
  rw [edge,band]
  ring

include h

lemma cycle {l : Label m} (ht : t < B*B) (hl : l ∈ I) :
    ∃ j, f.Live j ∧ i j = l ∧ j.val ∈ Ico (edge f a t) (edge f a (t+1)) := by
  obtain ⟨L,R,he,h₁,h₂⟩ := split_cycle ht hl
  obtain ⟨j,hj,hi,hp⟩ := h.mark he
  refine ⟨j,hj,hi,?_⟩
  rw [h.depth] at h₁ h₂
  have hv := Nat.mul_le_mul_right (stride B f.depth.val) h₁
  have hu := Nat.mul_le_mul_right (stride B f.depth.val) h₂
  rw [Nat.succ_mul] at hu
  rw [hp,mem_Ico,edge,edge]
  unfold stride at *
  omega

lemma slot_iff (g : Fin B) :
    (∃ x, j = h.slot g x) ↔ j.val ∈ Ico (edge f a (g.val*B)) (edge f a ((g.val+1)*B)) := by
  rw [edge_group,edge_group,Nat.succ_mul,mem_Ico]
  constructor
  · rintro ⟨x,rfl⟩
    simp only [slot]
    omega
  rintro ⟨h₁,h₂⟩
  exact ⟨⟨j.val-(a+g.val*band B f.depth.val),by omega⟩,Fin.ext (by simp only [slot]; omega)⟩

lemma locate {l : Label m} (g : Fin B) (ht : t < B) (hl : l ∈ I) :
    ∃ j, (∃ x, j = h.slot g x) ∧ f.Live j ∧ i j = l ∧
      j.val ∈ Ico (edge f a (g.val*B+t)) (edge f a (g.val*B+t+1)) := by
  have hb := Nat.mul_le_mul_right B g.isLt
  rw [Nat.succ_mul] at hb
  obtain ⟨j,hj,he,hv⟩ := h.cycle (t := g.val*B+t) (by omega) hl
  refine ⟨j,(h.slot_iff g).mpr ?_,hj,he,hv⟩
  rw [Nat.succ_mul]
  exact ⟨((edge_mono f a) (by omega : g.val*B ≤ g.val*B+t)).trans hv.1,
    hv.2.trans_le (edge_mono f a (by omega))⟩

end Node
end Hierarchy.Family
end STLC3
