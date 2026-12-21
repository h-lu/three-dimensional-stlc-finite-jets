/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StillMenu
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open STLC3.System System.Cut Motion Motion.Profile Tame
variable {m : ℕ} {v : Input m} {X : System m} {Z : Axis} {μ t : ℝ}
  {x y : State} {R M : Move} {k : ℕ}

namespace System.Cut.Pieces

/-- Pool a fixed finite collection of menus. The empty collection
still permits the ordinary vertex motions. -/
lemma pool {ι : Type} [Finite ι] (M : ι → Move) (h : ∀ i, Pieces X Z μ (M i)) :
    ∃ U, Pieces X Z μ U ∧ ∀ i z, M i z → U z := by
  have ha (s : Set ι) (hs : s.Finite) :
      ∃ U, Pieces X Z μ U ∧ ∀ i ∈ s, ∀ z, M i z → U z := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨_,.vertex,by simp⟩
    | @insert i s _ _ ih =>
      obtain ⟨U,hU,hu⟩ := ih
      refine ⟨_,.either (h i) hU,fun j hj z hz => ?_⟩
      rcases mem_insert_iff.mp hj with hj|hj
      · exact Or.inl (by rwa [hj] at hz)
      exact Or.inr (hu _ hj z hz)
  obtain ⟨U,hU,hu⟩ := ha univ (Set.finite_univ)
  exact ⟨U,hU,fun i => hu i (mem_univ _)⟩

lemma gather {ι : Type} [Finite ι] {P : ι → Move → Prop}
    (h : ∀ i, ∃ R, Pieces X Z μ R ∧ P i R)
    (hp : ∀ i R U, P i R → (∀ z, R z → U z) → P i U) :
    ∃ U, Pieces X Z μ U ∧ ∀ i, P i U := by
  choose M hm he using h
  obtain ⟨U,hu,hh⟩ := pool M hm
  exact ⟨U,hu,fun i => hp i (M i) U (he i) (hh i)⟩

end System.Cut.Pieces

namespace System.Cut

def HasStill (X : System m) (M : Move) :=
  ∀ v ∈ X.still, ∀ (hv : InCube v) (t : ℝ), 0 ≤ t → ∀ x, M (t,x,X.evolve hv t x)

lemma HasStill.mono (h : HasStill X M) (he : ∀ z, M z → R z) : HasStill X R :=
  fun v hv hu t ht x => he _ (h v hv hu t ht x)

theorem has_still (X : System m) (Z : Axis) (μ : ℝ) :
    ∃ M, Pieces X Z μ M ∧ HasStill X M := by
  let D := fun u : ↥X.still => steady.test (v := fun _ => u.val) (fixed u.property.2.1) X
  obtain ⟨M,hm,he⟩ := Pieces.pool D (X := X) (Z := Z) (μ := μ) (fun u =>
    steady_menu u.property.2.1 u.property.2.2 Z μ)
  refine ⟨M,hm,fun v hv hu t ht x => he ⟨v,hv⟩ _ ?_⟩
  exact steady_test hu X ht x

lemma HasStill.allows (h : HasStill X M) (hv : v ∈ X.still)
    (q : ℝ → State) (Z : Axis) (μ : ℝ) (k : ℕ) :
    ArcFlow.Allows ((options X Z μ M).many (k+1)) q X hv.2.1 := by
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact Eventually.of_forall fun s => ⟨_,.inr (.inr (h v hv _ t (le_of_lt ht) _)),
    options_hold _ _ _ _ (le_of_lt ht) _ k⟩

end System.Cut
end STLC3
