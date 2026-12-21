/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Alphabet
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Positions

variable {m : ℕ} {I J L R : List (Label m)} {n d : ℕ} {a : Label m} {w : Plan m}

/-- n complete cycles. For B groups of B cycles take n = B*B. -/
def cycles (n : ℕ) (I : List (Label m)) := (List.replicate n I).flatten

@[simp] lemma cycles_zero (I : List (Label m)) : cycles 0 I = [] := rfl

lemma cycles_succ (n : ℕ) (I : List (Label m)) :
    cycles (n+1) I = I ++ cycles n I := by simp [cycles,List.replicate_succ]

lemma cycles_add (n k : ℕ) (I : List (Label m)) :
    cycles (n+k) I = cycles n I ++ cycles k I := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add,cycles_succ,cycles_succ n,ih,List.append_assoc]

lemma mem_cycles (ha : a ∈ cycles n I) : a ∈ I := by
  induction n with
  | zero => simp at ha
  | succ n ih => rw [cycles_succ,List.mem_append] at ha; exact ha.elim id ih

def generate (n d : ℕ) : List (Label m) → List (Label m) :=
  Nat.rec (fun _ => []) (fun _ rec I =>
    (cycles n I).flatMap (fun a => rec (I.erase a) ++ [a])) d

def tree (n : ℕ) (I : List (Label m)) := generate n I.length I

def expand (n : ℕ) (I J : List (Label m)) :=
  J.flatMap (fun a => tree n (I.erase a) ++ [a])

@[simp] lemma tree_empty (n : ℕ) : tree n ([] : List (Label m)) = [] := rfl

lemma tree_eq (n : ℕ) (I : List (Label m)) : tree n I = expand n I (cycles n I) := by
  cases I with
  | nil => simp [cycles,expand]
  | cons a I =>
    change (cycles n (a::I)).flatMap
      (fun j => generate n I.length ((a::I).erase j) ++ [j]) = _
    apply List.flatMap_congr
    intro j hj
    have he : ((a::I).erase j).length = I.length := by
      rw [List.length_erase_of_mem (mem_cycles hj),List.length_cons,Nat.add_sub_cancel]
    simp only [tree,he]

lemma tree_on {a : Label m} (h : a ∈ tree n I) : a ∈ I := by
  suffices ∀ (d : ℕ) (I : List (Label m)), a ∈ generate n d I → a ∈ I from this _ _ h
  intro d
  induction d with
  | zero => intro I h; exact False.elim (List.not_mem_nil h)
  | succ d ih =>
    intro I h
    change a ∈ (cycles n I).flatMap (fun j => generate n d (I.erase j) ++ [j]) at h
    obtain ⟨j,hj,ha⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp ha with h'|h'
    · exact List.mem_of_mem_erase (ih _ h')
    · exact List.mem_singleton.mp h' ▸ mem_cycles hj

lemma tree_length (n : ℕ) (I : List (Label m)) :
    n*I.length ≤ (tree n I).length := by
  have he : (cycles n I).length = n*I.length := by
    induction n with
    | zero => simp
    | succ n ih => rw [cycles_succ,List.length_append,ih,Nat.succ_mul,add_comm]
  rw [← he,tree_eq]
  suffices ∀ J : List (Label m), J.length ≤ (expand n I J).length from this _
  intro J
  induction J with
  | nil => simp
  | cons a J ih =>
    rw [show expand n I (a::J) = (tree n (I.erase a) ++ [a]) ++ expand n I J from rfl,
      List.length_cons,List.length_append,List.length_append,List.length_singleton]
    omega

/-- Recover a marked position and its entire child plan from the
letters alone. The two adjoining lists of positions are retained. -/
lemma split_tree (he : w.letters = tree n I) (h : cycles n I = L ++ a :: R) :
    ∃ (p u v : Plan m) (ρ t : ℝ), w = p ++ (u ++ [((a,ρ),t)]) ++ v ∧
      p.letters = expand n I L ∧ u.letters = tree n (I.erase a) ∧
      v.letters = expand n I R := by
  rw [tree_eq,h,expand,List.flatMap_append,List.flatMap_cons] at he
  obtain ⟨p,q,rfl,hp,hq⟩ := List.map_eq_append_iff.mp he
  obtain ⟨z,v,rfl,hz,hv⟩ := List.map_eq_append_iff.mp hq
  obtain ⟨u,y,rfl,hu,hy⟩ := List.map_eq_append_iff.mp hz
  obtain ⟨⟨⟨j,ρ⟩,t⟩,rfl,hj⟩ := List.map_eq_singleton_iff.mp hy
  change j = a at hj
  subst j
  exact ⟨p,u,v,ρ,t,by simp,hp,hu,hv⟩

end Positions
end STLC3
