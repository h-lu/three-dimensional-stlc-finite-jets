/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.InwardConclusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

namespace Node
variable {h : f.Node a I} {V : View H} {C : Lens V} {ν : Power}
variable {w : PlaneWeight} {ρ : ℝ} {t A₀ L : ℕ} {p : Fin B} {d : Label m}
open Taylor Transport.FlowWord
open MonotoneChart PlaneWeight
variable {j' y : Fin n}
variable {Ξ : Finset Power} 

open FastSector.Monom
variable {P : FastSector.Pattern C} {Ω : Set (Label m × Bool)} {Q : ℝ → State}

variable {c e o w₀ : ℕ} {τ : Bool}


variable {x z j₀ j₁ : Fin n} {M T N₀ : Value tiny} {σ : ℝ}

variable {d₀ : FastLabel F X} {P' : FastSector.Pattern (C.pivot d₀)}
    {Δ : Finset ℝ} {L₀ : Individual C (i z)} {J : Individual C (i x)}

/-- The first four cycles are used to exclude a cheap terminal band.
The rest provide one subinterval avoiding the finite grid of ratios. -/
def inwardSpace (m L : ℕ) := 4 + spaced (L^2+1) (riseSpace m 4)

theorem Clear.inward_short (W : h.Clear P g l r) (A : f.Scene b α μ R k)
    (D₀ : h.Split P g) (ha : P.Quiet) (hp : P.key ≠ 0) (hn : C.ε < 0)
    (hb : H.Bounded L Δ) (hk : H.Ample L K) (hf : h.OffTable C g Δ)
    (U : h.Aligned P g l r) (hs : l + inwardSpace m L ≤ r) : False := by
  rw [inwardSpace,← Nat.add_assoc] at hs
  have h₄ := (Nat.le_add_right _ _).trans hs
  have hr := (hk.wide V C P).2.1
  have T : h.Inward P g (l+4) r :=
    ⟨W.shrink (Nat.le_add_right _ _) le_rfl,D₀,ha,hr,hn,hp,
      W.costly A D₀ ha hr hn hp h₄⟩
  obtain ⟨c,hl,hu,hg⟩ := T.grid A hs
  have V₀ : h.Sorting P g c (c+riseSpace m 4) L Δ := ⟨T.shrink hl hu,hb,hf,hg⟩
  exact V₀.impossible A (U.shrink ((Nat.le_add_right _ _).trans hl) hu) hk le_rfl

def pivotSpace (F : Frame) (X : System m) (L : ℕ) :=
  spaced (Nat.card (FastLabel F X)*20) (inwardSpace m L)

theorem Tested.inward_short (U : h.Tested V Ξ l r)
    (Z : h.Zone P c o) (hl : l ≤ c) (hr : o ≤ r)
    (A : f.Scene b α μ R k) (hc : f.Common)
    (D₀ : h.Split P g) (ha : P.Quiet) (hp : P.key ≠ 0) (hn : C.ε < 0)
    (hb : H.Bounded L Δ) (hk : H.Ample L K) (hf : h.OffTable C g Δ)
    (hg : c < g.val) (ho : g.val < o)
    (hs : spaced 20 (pivotSpace F X L) ≤ B) : False := by
  obtain ⟨u,W⟩ := Z.clear A hg.le ho hs
  obtain ⟨v,hu,hv,G⟩ := U.aligned Z hl hr ha hn A hc hg ho W.bound
    (show u + spaced (Nat.card (FastLabel F X)*20) (inwardSpace m L) ≤
      u + pivotSpace F X L from le_rfl)
  exact (W.shrink hu hv).inward_short A D₀ ha hp hn hb hk hf G le_rfl

end Node
end Hierarchy.Family

end STLC3
