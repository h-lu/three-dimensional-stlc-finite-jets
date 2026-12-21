/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Stage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open STLC3.System
variable {m : ℕ} {X : System m} {F : Frame} {a c t δ : ℝ} {B : X.Region}
    {b : ℝ≥0} {M N : System.Move} {n k : ℕ} {S U : Set (State × ℝ)}
    {x y : State} {p : Plane} {s r : State × ℝ} {w u v : Plan m}
    {D : PriceData X} {J : PriceData X.opposite}

variable {γ : ℝ → Plane} {C η ε l α q : ℝ} {j : Label m}

variable {U₁ U₂ : ℝ → Set State} {M₁ M₂ : Move} {μ : ℝ} {L Z : Axis}

variable {Y : System m} {P : Depot X} {Q : Depot Y} {L₁ L₂ : Layout m}

open System.Cut

/-- The full two-sided comparison at any fixed finite word and test
sizes, with the two extra source families inserted before prices.
Both geometric cases are included. -/
theorem Stage.uniform (ho : F.Oriented X) (hX : X.drift 0 = 0) (hf : ¬X.PowerBall)
    (ha : 0 < a) (hs : X.Sources U₁) (hu : X.opposite.Sources U₂)
    (hi : Initial U₁) (hj : Initial U₂)
    (hm : Pieces X F.Z μ M) (hn : Pieces X.opposite (-F.Z) μ N) (n k : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∃ G : Stage F X X.opposite a
          ((options X F.Z μ M).many n) ((options X.opposite (-F.Z) μ N).many k) n k,
        G.left.T = t ∧ G.right.T = t ∧ G.left.B = X.region ∧ G.right.B = X.opposite.region ∧
        U₁ t ×ˢ {0} ⊆ G.left.S ∧ U₂ t ×ˢ {0} ⊆ G.right.S := by
  obtain ⟨V,W,hv,hw,h₁,h₂,he⟩ := cut_cases ho hX hf ha (hs.union (X.paths_sources 1))
    (hu.union (X.opposite.paths_sources 1)) (hi.union (X.paths_initial 1))
    (hj.union (X.opposite.paths_initial 1)) (fun _ _ h => Or.inr h)
    (fun _ _ h => Or.inr h) hm hn n k
  obtain ⟨_,hc⟩ := chart_exists X.region
  obtain ⟨_,hc'⟩ := chart_exists X.opposite.region
  filter_upwards [he,hv.depot hc,hw.depot hc'] with t ht h₃ h₄
  obtain ⟨H⟩ := ht
  obtain ⟨A,hA,hT,hB,_⟩ := h₃
  obtain ⟨J,hJ,hT',hB',_⟩ := h₄
  have hv : X.paths 1 A.T ×ˢ {0} ⊆ A.S := by
    rw [hA,hT]
    exact fun _ h => h₁ t ⟨Or.inr h.1,h.2⟩
  have hw : X.opposite.paths 1 J.T ×ˢ {0} ⊆ J.S := by
    rw [hJ,hT']
    exact fun _ h => h₂ t ⟨Or.inr h.1,h.2⟩
  have hcut : F.CutBounds a A.T A.S J.S ((options X F.Z μ M).many n)
      ((options X.opposite (-F.Z) μ N).many k) := by
    rw [hT,hA,hJ]
    exact H
  refine ⟨⟨A,J,hT.trans hT'.symm,hv,hw,options_lists ..,options_lists ..,ha,hcut⟩,
    hT,hT',hB,hB',?_,?_⟩
  · change _ ⊆ A.S
    rw [hA]
    exact fun _ h => h₁ t ⟨Or.inl h.1,h.2⟩
  change _ ⊆ J.S
  rw [hJ]
  exact fun _ h => h₂ t ⟨Or.inl h.1,h.2⟩

open Positions

theorem Stage.forced (G : Stage F X X.opposite a M N n k)
    (hst : X.STLC) (hb : a ≤ (b:ℝ)/2)
    (h₁ : ∀ i ∈ L₁, 1 ≤ i.2) (h₂ : ∀ i ∈ L₂, 1 ≤ i.2)
    (hl : L₁.length ≤ n) (hr : L₂.length ≤ k)
    {d : ℕ} (hd : 2 ≤ d) (h : L₁.map Prod.fst = tree d (alphabet m))
    (h' : L₂.map Prod.fst = tree d (alphabet m))
    {K : ℝ} (hK : 1 ≤ K) (hs : L₁.Spread K) (hs' : L₂.Spread K) :
    let A := G.left.price L₁ h₁
    let B := G.right.price L₂ h₂
    let g := F.gap A B b
    (∃ j, ∃ᶠ ε in 𝓝[>] (0:ℝ), Witness F A b (G.margin b) K d g j ε) ∨
    (∃ j, ∃ᶠ ε in 𝓝[>] (0:ℝ), Witness F.flip B b (G.margin b) K d g j ε) := by
  have hp : 0 < b := by
    change 0 < (b:ℝ)
    linarith only [hb,G.penalty]
  exact Positions.forced (G.separated h₁ h₂ hl hr hb) (G.margin_pos hp) hp hst hd h h' hs hs' hK

end STLC3
