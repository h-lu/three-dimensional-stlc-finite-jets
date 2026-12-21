/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GroupTurning
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Visit Tame.Preparation
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c : ℝ}
    {α μ : ℝ} {R : System.Move} {d k₀ : ℕ}
    {f : Family B D F i X univ K} {j k l : Fin n}

open Transport Scale

variable {κ : Type} {N : ℕ} {r : Fin n}
  {x y : Fin N} {D₀ : ℝ → ℝ}


open IntervalChain
theorem slow_criterion (k d : ℕ) : ∃ M : ℕ, 0 < M ∧
    ∀ {κ : Type} [Fintype κ] [Nontrivial κ] {N B D n m : ℕ} {F : Frame}
      {i : Fin n → Label m} {X : System m} {K : ℝ} {b : ℝ≥0} {α μ : ℝ}
      {R : System.Move} {k₀ : ℕ} {f : Family B D F i X univ K} (G : GroupWord f κ N),
      Fintype.card κ = k → X.Cutoff d → f.Scene b α μ R k₀ → f.Common →
      (∀ a, X.vertex (G.letter a) 0 = 0) → ¬Blocks univ M (Loaded G.l) := by
  obtain ⟨M,hM,h⟩ := marked_criterion k d
  refine ⟨M,hM,?_⟩
  intro κ _ _ N B D n m F i X K b α μ R k₀ f G hk hd A hc hs hw
  obtain ⟨W,hin,hw'⟩ := hw
  have ho : Function.Surjective G.l := by
    intro a
    obtain ⟨x,_,he⟩ := hw' 0 hM a
    exact ⟨x,he⟩
  have hg := G.slow A (W.a 0) ho hc hs
  obtain ⟨o,L,e,H⟩ := hg.choose
  let U := G.drawn e
  have hgeo : (G.raw.plain e).Geometry d := by
    refine ⟨U.reduced,U.linked,fun x => H.checked x _,U.closure ho hd,Portion.short_of_span ?_⟩
    intro x
    rw [G.raw.span]
    exact hg.length x
  exact h _ hk hgeo H.budget H.marks (fun x y _ _ => H.costly x y) A.actual A.law U ⟨W,hin,hw'⟩

end Hierarchy.Family
end STLC3
