/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CyclePeak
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
    {α : Type} {u : Ultrafilter α} {s : α → ℝ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] 
    {f : Family B D F i X univ K} {j k l : Fin n}

open Transport Scale

variable {κ : Type} {N : ℕ} {G : Portion κ N} {r : Fin n}
  {x y : Fin N} {D₀ : ℝ → ℝ}

open IntervalChain

lemma direction_precision (k : ℕ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/16 ∧
    ((k:ℝ)+(k+1))*((k:ℝ)*(3*δ)) < 1 := by
  let c := ((k:ℝ)+(k+1))*k*3
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨1/(16+c),by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith),?_⟩
  rw [show ((k:ℝ)+(k+1))*(k*(3*(1/(16+c)))) = c/(16+c) from by unfold c; ring,
    div_lt_one (by positivity)]
  linarith

/-- Unmarked case of the local repetition criterion. Only the alphabet
cardinality and the order of truncation enter the bound. -/
theorem unmarked_criterion (k d : ℕ) : ∃ M : ℕ, 0 < M ∧
    ∀ {κ : Type} [Fintype κ] [Nontrivial κ] {N : ℕ} (G : Portion κ N)
      {A : κ → ℝ} {D₀ : ℝ → ℝ}, Fintype.card κ = k → G.Limits d A D₀ →
    ∀ {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
      {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c : ℝ}
      {f : Family B D F i X univ K} {r : Fin n},
      f.Realizes P Q b c → Drawn f G r → ¬Blocks univ M (Loaded G.l) := by
  obtain ⟨δ,hδ,hs,hk⟩ := direction_precision k
  obtain ⟨q,hq,hu⟩ := Portion.direction_count d hδ hs
  refine ⟨((3+1)*(q*2))*4,by omega,?_⟩
  intro κ _ _ N G A D₀ he h B D n m F i X Y K b P Q c f r hr H hw
  have hp : (Fintype.card (κ ⊕ Option κ) : ℝ)*(Fintype.card κ*(3*δ)) < 1 := by
    simpa [Fintype.card_sum,Fintype.card_option,he] using hk
  have hx := (hw.cycles G.E)
  obtain ⟨x,_⟩ := hw
  obtain ⟨a,b,_,h₁,hm⟩ := hx.clean
    (P := fun i j => ¬ max (G.bracket i j) 0 ≲ₐ G.fare D₀)
    (by omega) (fun {_} => H.exceptions h hr (x.a 0))
  obtain ⟨u,ha,v,hb,huv,h₂,h₃⟩ := h₁.hit (by decide : 0 < 2)
    ((hu G h).restrict (subset_univ _))
  exact H.no_pair h hδ hp huv h₂ (fun i j hi hj e =>
    not_not.mp (hm i j (ha.1.trans hi) (hj.trans hb.2) e)) h₃

end Hierarchy.Family
end STLC3
