/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ForcedProfile
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Positions

variable {m : ℕ} {B d : ℕ} {I L : List (Label m)}

/-- Number of slots, including all the empty ones, at a node with d letters. -/
def width (B : ℕ) (d : ℕ) : ℕ :=
  Nat.rec 0 (fun a w => (B*B*(a+1))*(w+1)) d

def stride (B d : ℕ) := width B d + 1

/-- Number of slots in one group at a node with d+1 letters. -/
def band (B d : ℕ) := stride B d * (B*(d+1))

@[simp] lemma width_zero (B : ℕ) : width B 0 = 0 := rfl

lemma width_succ (B d : ℕ) : width B (d+1) = (B*B*(d+1)) * stride B d := rfl

lemma width_band (B d : ℕ) : width B (d+1) = B * band B d := by
  rw [width_succ,band]
  ring

lemma stride_pos (B d : ℕ) : 0 < stride B d := Nat.succ_pos _

lemma band_pos (hb : 0 < B) (d : ℕ) : 0 < band B d :=
  Nat.mul_pos (stride_pos _ _) (Nat.mul_pos hb (Nat.succ_pos _))

lemma cycles_length (n : ℕ) (I : List (Label m)) : (cycles n I).length = n * I.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [cycles_succ,List.length_append,ih,Nat.succ_mul,add_comm]

lemma expand_size {r : ℕ} (hw : ∀ a ∈ I, (tree (B*B) (I.erase a)).length = r)
    (hl : ∀ a ∈ L, a ∈ I) :
    (expand (B*B) I L).length = L.length * (r+1) := by
  induction L with
  | nil => simp [expand]
  | cons a L ih =>
    rw [show expand (B*B) I (a::L) =
      (tree (B*B) (I.erase a) ++ [a]) ++ expand (B*B) I L from rfl,
      List.length_append,List.length_append,List.length_singleton,List.length_cons,
      hw a (hl a List.mem_cons_self),ih (fun j hj => hl j (List.mem_cons_of_mem a hj)),
      Nat.succ_mul,add_comm]

theorem tree_size (B : ℕ) (hd : I.length = d) :
    (tree (B*B) I).length = width B d := by
  induction d generalizing I with
  | zero => rw [List.length_eq_zero_iff.mp hd,tree_empty]; rfl
  | succ d ih =>
    have hw (a) (ha : a ∈ I) : (tree (B*B) (I.erase a)).length = width B d :=
      ih (by rw [List.length_erase_of_mem ha,hd,Nat.add_sub_cancel])
    rw [tree_eq,expand_size hw (fun _ h => mem_cycles h),cycles_length,hd]
    rfl

lemma expanded_width (B : ℕ) (hd : I.length = d+1) (hl : ∀ a ∈ L, a ∈ I) :
    (expand (B*B) I L).length = L.length * stride B d :=
  expand_size (r := width B d) (fun a ha =>
    tree_size B (by rw [List.length_erase_of_mem ha,hd,Nat.add_sub_cancel])) hl

lemma group_size (B : ℕ) (hd : I.length = d+1) :
    (expand (B*B) I (cycles B I)).length = band B d := by
  rw [expanded_width B hd (fun _ h => mem_cycles h),cycles_length,hd,mul_comm]
  rfl

end Positions
end STLC3
