/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowCriterion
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


lemma lookup (f : Family B D F i X univ K) (s : ℝ) (j : Fin n) :
    (f.priced s)[j.val]? = some ((i j,f.coeffs s j),f.dur s j) := by
  rw [Family.priced,plan,List.getElem?_ofFn,dite_eq_left j.isLt]

include h

lemma realization :
    ∃ s p w v, f.priced s = p ++ w ++ v ∧ p.length = a ∧ Stopped (B*B) I w ∧
      ∀ j, 0 < f.dur s j → f.Live j := by
  have hh : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ j, 0 < f.dur s j → f.Live j := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : f.Live j
    · exact Eventually.of_forall fun _ _ => hj
    exact (f.dead_zero hj).mono fun _ hs ht => (ht.ne' hs).elim
  obtain ⟨s,⟨_,_,p,w,v,he,hp,hw⟩,hs⟩ := (h.priced.and hh).exists
  exact ⟨s,p,w,v,he,hp,hw,hs⟩

lemma distinct : I.Nodup := by
  obtain ⟨_,_,_,_,_,_,hw,_⟩ := h.realization
  exact hw.distinct

lemma entry (h₁ : a ≤ j.val) (h₂ : j.val < a+width B I.length) : i j ∈ I := by
  obtain ⟨s,p,w,v,he,hp,hw,_⟩ := h.realization
  have ht := tree_size B (I := I) rfl
  rw [← hw.labels,Plan.letters,List.length_map] at ht
  have hk : j.val-p.length < w.length := by omega
  have hh := lookup f s j
  rw [he,List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (by omega),List.getElem?_eq_getElem hk,Option.some.injEq] at hh
  apply tree_on (n := B*B)
  rw [← hw.labels,Plan.letters,List.mem_map]
  exact ⟨_,List.getElem_mem hk,congrArg (fun x => x.1.1) hh⟩

lemma contains (g : Fin B) (x : Fin (band B f.depth.val)) : i (h.slot g x) ∈ I := by
  apply h.entry (Nat.le_add_right _ _)
  rw [h.depth,width_band]
  have hg := Nat.mul_le_mul_right (band B f.depth.val) g.isLt
  rw [Nat.succ_mul] at hg
  simp only [slot]
  omega

end Node
end Hierarchy.Family
end STLC3
