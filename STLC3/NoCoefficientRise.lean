/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RiseBlocks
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

namespace Sorting
variable (W : h.Sorting P g l r L Δ) (A : f.Scene b α μ R k)
include W A

theorem no_rise (U : h.Aligned P g l r) (hk : H.Ample L K)
    (hs : l + riseSpace m N ≤ r) :
    ∃ c, l ≤ c ∧ c+N ≤ r ∧ h.Decreases P g c (c+N) := by
  by_contra! hn
  let E (c : ℕ) (p : Fin n × Fin n) :=
    ∃ j' z, h.Complete P g c (c+N) true p.1 p.2 j' z ∧ P.B (i p.1) < P.B (i z)
  have hf (c) (hl : l ≤ c) (hr : c+(N+3) ≤ r) : ∃ p, E c p := by
    have hd := hn c hl (by omega)
    unfold Decreases at hd
    push Not at hd
    obtain ⟨x,j,j',z,J,hi⟩ := hd
    exact ⟨(x,j),j',z,J,hi⟩
  unfold riseSpace at hs
  obtain ⟨c,p,hc,he,hi⟩ := spaced_repeat (fun p : Fin n × Fin n => (i p.1,i p.2)) hs E hf
  have hr (s) : c s + N ≤ r := le_trans (Nat.add_le_add_left (Nat.le_add_right N 3) _) (hc s).2.1
  have hl (s) := (hc s).1
  obtain ⟨j₀,z₀,J₀,hi₀⟩ := (hc 0).2.2
  obtain ⟨j₁,z₁,J₁,hi₁⟩ := (hc 1).2.2
  obtain ⟨j₂,z₂,J₂,hi₂⟩ := (hc 2).2.2
  have D₀ := J₀.extend (hl 0) (hr 0)
  obtain ⟨d,P',hd,T,Z⟩ := U.passage W.toClear W.neg D₀
  have hj (s) : i (p s).2 = d.val := (congrArg Prod.snd (hi s 0)).trans hd
  obtain ⟨W₀,hu₀⟩ := W.pivot_rise hk T Z.toClear Z.neg D₀ hd hi₀
  obtain ⟨W₁,hu₁⟩ := W.pivot_rise hk T Z.toClear Z.neg
    (J₁.extend (hl 1) (hr 1)) (hj 1) hi₁
  obtain ⟨W₂,hu₂⟩ := W.pivot_rise hk T Z.toClear Z.neg
    (J₂.extend (hl 2) (hr 2)) (hj 2) hi₂
  have hw := hk.spread _ _ P'
  have he₁ := he 0 1 (by decide)
  have he₂ := he 1 2 (by decide)
  have R₁ := W₁.after_drop A hw hu₁ W₀ hu₀ (J₀.right.cell.before J₁.left.cell (by omega))
  have R₂ := W₂.after_drop A hw hu₂ W₁ hu₁ (J₁.right.cell.before J₂.left.cell (by omega))
  have ho : c 1 + N + 3 ≤ c 2 := by omega
  obtain ⟨G⟩ := Z.spare (J₁.left.cell.extend (hl 1) le_rfl)
    ((T.play J₂.left).extend ho (hr 2)) ((hl 1).trans (Nat.le_add_right _ _))
    (ho.trans ((Nat.le_add_right _ _).trans (hr 2)))
  exact R₂.impossible A R₁ hk.econ (J₁.right.cell.before J₂.left.cell (by omega))
    (congrArg (V.pivot d).height (congrArg Prod.fst (hi 1 2))) G

end Sorting
end Node
end Hierarchy.Family

end STLC3
