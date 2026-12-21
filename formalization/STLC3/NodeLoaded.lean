/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NodeGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain

lemma blocks_of_choices {κ : Type} [Fintype κ] [Nonempty κ] {B n : ℕ} {l : Fin n → κ}
    (hB : 0 < B) (x : Fin B → κ → Fin n) (hl : ∀ i a, l (x i a) = a)
    (ho : ∀ i j, i < j → ∀ a b, x i a ≤ x j b) : Blocks univ B (Loaded l) := by
  let k : ℕ → Fin B := fun t => if ht : t < B then ⟨t,ht⟩ else ⟨0,hB⟩
  choose a _ ha using fun i => Finset.exists_min_image Finset.univ (x (k i)) Finset.univ_nonempty
  choose b _ hb using fun i => Finset.exists_max_image Finset.univ (x (k i)) Finset.univ_nonempty
  let W : Series (Fin n) B :=
    ⟨fun i => x (k i) (a i),fun i => x (k i) (b i),fun i _ => ha i _ (Finset.mem_univ _),
      fun i j hij hj => ho (k i) (k j) (by
        simp only [k,dite_eq_left hj,dite_eq_left (hij.trans hj)]
        exact hij) _ _⟩
  refine ⟨W,fun _ _ => ⟨trivial,trivial⟩,fun i _ r =>
    ⟨x (k i) r,⟨ha i _ (Finset.mem_univ r),hb i _ (Finset.mem_univ r)⟩,hl _ _⟩⟩

end IntervalChain

namespace Hierarchy.Family
open Times Positions IntervalChain
variable {B D n m a : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {t : ℕ}

namespace Node
variable (h : f.Node a I)


lemma loaded (g : Fin B) : Blocks univ B (Loaded (h.group g).l) := by
  let _ : Nontrivial (Fin I.length) := Fin.nontrivial_iff_two_le.mpr h.size
  choose x hx he using fun t : Fin B => h.occurs g t.isLt
  refine blocks_of_choices (Nat.zero_lt_of_lt g.isLt) x hx ?_
  intro u v huv l r
  apply (h.index g).le_iff_le.mp
  exact le_of_lt (((he u l).2.trans_le (edge_mono f a (Nat.add_le_add_left huv _))).trans_le
    (he v r).1 : (h.index g (x u l)).val < (h.index g (x v r)).val)

include h in
lemma size_bound : I.length ≤ D := by
  rw [h.depth]
  exact f.depth.isLt

end Node
end Hierarchy.Family
end STLC3
