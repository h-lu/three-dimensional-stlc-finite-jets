/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NodeLabels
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

variable {l : Label m} {L R : List (Label m)}

lemma split_cycle (ht : t < B*B) (hl : l ∈ I) :
    ∃ L R, cycles (B*B) I = L ++ l :: R ∧
      t*I.length ≤ L.length ∧ L.length < (t+1)*I.length := by
  obtain ⟨p,q,hq⟩ := List.mem_iff_append.mp hl
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le ht
  refine ⟨cycles t I ++ p,q ++ cycles s I,?_,?_⟩
  · rw [hs,show t+1+s = t+(s+1) by omega,cycles_add,cycles_succ]
    simp [hq]
  have hh := congrArg List.length hq
  rw [List.length_append,List.length_cons] at hh
  rw [List.length_append,cycles_length,Nat.succ_mul]
  omega

include h

lemma mark (he : cycles (B*B) I = L ++ l :: R) :
    ∃ j, f.Live j ∧ i j = l ∧ j.val = a + L.length * stride B f.depth.val + width B f.depth.val := by
  obtain ⟨s,p,w,v,hw,hp,ho,hs⟩ := h.realization
  obtain ⟨q,u,z,ρ,t,heq,hq,hu,_,_,ht⟩ := ho.mark L l R he
  have hl : ∀ b ∈ L, b ∈ I := fun b hb =>
    mem_cycles (n := B*B) (by rw [he]; exact List.mem_append_left _ hb)
  have hm : l ∈ I := mem_cycles (n := B*B) (by rw [he]; simp)
  have hq' := expanded_width B h.depth hl
  rw [← hq,Plan.letters,List.length_map] at hq'
  have hu' := tree_size B (I := I.erase l) (d := f.depth.val)
    (by rw [List.length_erase_of_mem hm,h.depth,Nat.add_sub_cancel])
  rw [← hu,Plan.letters,List.length_map] at hu'
  let r := (p ++ q ++ u).length
  have hg : f.priced s = (p ++ q ++ u) ++ ((l,ρ),t) :: (z ++ v) := by
    rw [hw,heq]
    simp only [List.append_assoc,List.nil_append,List.cons_append]
  have hn : r < n := by
    have hh := congrArg List.length hg
    rw [Family.priced,plan,List.length_ofFn,List.length_append,List.length_cons] at hh
    omega
  let j : Fin n := ⟨r,hn⟩
  have hh := lookup f s j
  rw [hg,List.getElem?_append_right (le_refl _),Nat.sub_self,List.getElem?_cons_zero,
    Option.some.injEq] at hh
  have hc : t = f.dur s j := congrArg Prod.snd hh
  refine ⟨j,hs j (hc ▸ ht),congrArg (fun x => x.1.1) hh.symm,?_⟩
  simp only [j,r,List.length_append,hp,hq',hu']

end Node
end Hierarchy.Family
end STLC3
