/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SwitchEvents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {κ : Type} {n k p q : ℕ} {i j a b : Fin n} {l : Fin n → κ} {r : κ}
    {P : Fin n → Fin n → Prop}


/-- All letters occur on the closed interval, with no distinguished
first or last letter. -/
def Loaded (l : Fin n → κ) (i j : Fin n) := ∀ a, ∃ t ∈ Icc i j, l t = a

lemma Loaded.lt [Nontrivial κ] (h : Loaded l i j) : i < j := by
  obtain ⟨r,hr⟩ := exists_ne (l i)
  obtain ⟨t,⟨ha,hb⟩,he⟩ := h r
  exact (ha.lt_of_ne (by intro e; exact hr (he.symm.trans (congrArg l e.symm)))).trans_le hb

lemma Blocks.cycles [Nontrivial κ] (h : Blocks univ (k*4) (Loaded l)) (r : κ) :
    Blocks univ k (Cycle l r) := by
  obtain ⟨W,_,h⟩ := h
  have hp (a : ℕ) : ∃ t, a < k*4 → t ∈ Icc (W.a a) (W.b a) ∧ l t = r := by
    by_cases ha : a < k*4
    · obtain ⟨t,ht⟩ := h a ha r
      exact ⟨t,fun _ => ht⟩
    exact ⟨W.a a,fun he => (ha he).elim⟩
  choose t ht using hp
  have hm (i j : ℕ) (hi : i < j) (hj : j < k*4) : t i ≤ t j :=
    (ht i (hi.trans hj)).1.2.trans ((W.gap i j hi hj).trans (ht j hj).1.1)
  refine ⟨⟨fun i => t (i*4),fun i => t (i*4+3),
    fun _ hi => hm _ _ (by omega) (by omega),fun _ _ hij hj => hm _ _ (by omega) (by omega)⟩,
    fun _ _ => ⟨trivial,trivial⟩,?_⟩
  intro i hi
  refine ⟨(ht _ (by omega)).2,(ht _ (by omega)).2,fun a => ?_⟩
  obtain ⟨w,hw,he⟩ := h (i*4+1) (by omega) a
  refine ⟨w,⟨?_,?_⟩,he⟩
  · exact (ht (i*4) (by omega)).1.2.trans
      ((W.gap _ (i*4+1) (by omega) (by omega)).trans hw.1)
  exact (hw.2.trans (W.gap _ (i*4+2) (by omega) (by omega))).trans_lt
    ((h (i*4+2) (by omega)).lt.trans_le
      ((W.gap _ (i*4+3) (by omega) (by omega)).trans (ht _ (by omega)).1.1))

end IntervalChain

namespace Hierarchy.Family
open Times Param Hinge Visit Tame.Preparation
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c : ℝ}
    {α : Type} {u : Ultrafilter α} {s : α → ℝ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] 
    {f : Family B D F i X univ K} {j k l : Fin n}

open Transport Scale

variable {κ : Type} {N : ℕ} {G : Portion κ N} {r : Fin n}
  {x y : Fin N} {D₀ : ℝ → ℝ}

open IntervalChain

/-- Marked case of the local repetition criterion. N is chosen
before the word, chart, positions, alphabets and all scales. -/
theorem marked_criterion (k d : ℕ) : ∃ M : ℕ, 0 < M ∧
    ∀ {κ : Type} [Fintype κ] [Nontrivial κ] {N : ℕ} (G : Portion κ N),
    Fintype.card κ = k → G.Geometry d → G.Budget → G.Marks →
    (∀ x y : Fin N, x.val+1 = y.val →
      G.l x ∈ G.marked ∨ G.l y ∈ G.marked → G.costly x y) →
    ∀ {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
      {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c : ℝ}
      {f : Family B D F i X univ K} {r : Fin n},
      f.Realizes P Q b c → f.PriceLaw → Drawn f G r → ¬Blocks univ M (Loaded G.l) := by
  obtain ⟨M,hM,hu⟩ := Portion.marked_count k d
  refine ⟨M*4,by omega,?_⟩
  intro κ _ _ N G hk hg hb hm hc B D n m F i X Y K b P Q c f r hr hl H hw
  exact hu G hk hg hb hm (H.marked_events hr hl hg hm hc) (hw.cycles G.E)

end Hierarchy.Family
end STLC3
