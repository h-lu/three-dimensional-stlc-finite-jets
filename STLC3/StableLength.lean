/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SortingLength
public import STLC3.ComparableBound
public import STLC3.RadiusDirection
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

theorem SeparatedPowers.short (U : h.SeparatedPowers V Ξ l r)
    (W : h.Stable V Ξ l r) (A : f.Scene b α μ R k) (hc : f.Common)
    (hr : AxisChoice.Ready F X) (hi : H.Includes Ξ)
    (ht : H.tracePowers ⊆ Ξ) (hv : H.pivotPowers ⊆ Ξ)
    (hb : H.Bounded L Δ) (hk : H.Ample L K)
    (hs : l + (3 + spaced Δ.card 1) ≤ r)
    (hu : spaced 20 (eventSpace m 3) ≤ B) (hd : spaced 20 (pivotSpace F X L) ≤ B) :
    False := by
  have T : h.Tested V Ξ l r := ⟨W,U.between,hv,ht,hi⟩
  have hh : 0 < spaced Δ.card 1 := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  obtain ⟨C,P,Z⟩ := U.zone W A hc hr ht (by omega)
  have D₀ (g : Fin B) (hl : l+1 ≤ g.val) (ho : g.val < r-1) : h.Split P g :=
    U.split_cost W hi (Z.restrict hl ho (Nat.lt_succ_self _)) (by omega) (by omega)
  obtain ⟨ha,hp,hn⟩ := Z.decreasing A D₀ (hk.wide _ _ _) hu
  have Z' := Z.restrict (c := l+2) (by omega) le_rfl (by omega)
  obtain ⟨g,hl,ho,hf⟩ := Z'.off_table (Δ := Δ) A hn (by omega)
  exact T.inward_short Z (by omega) (by omega) A hc (D₀ g (by omega) ho)
    ha hp hn hb hk hf hl ho hd

theorem Stable.short (W : h.Stable V Ξ l r) (A : f.Scene b α μ R k) (hc : f.Common)
    (hr : AxisChoice.Ready F X) (hi : H.Includes Ξ)
    (ht : H.tracePowers ⊆ Ξ) (hv : H.pivotPowers ⊆ Ξ)
    (hb : H.Bounded L Δ) (hk : H.Ample L K)
    (hs : l + max H.comparableBound (3 + spaced Δ.card 1) ≤ r)
    (hg : GroupLimit X D B)
    (hu : spaced 20 (eventSpace m 3) ≤ B) (hd : spaced 20 (pivotSpace F X L) ≤ B) :
    False := by
  have U := W.separated A hc hr hg hi (Nat.add_le_add_left (le_max_left _ _) _ |>.trans hs)
  exact U.short W A hc hr hi ht hv hb hk ((Nat.add_le_add_left (le_max_right _ _) _).trans hs)
    hu hd

end Node
end Hierarchy.Family

end STLC3
