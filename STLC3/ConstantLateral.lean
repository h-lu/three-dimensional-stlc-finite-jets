/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NoCoefficientRise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

def Pattern.Uniform (P : Pattern C) :=
  ∀ ⦃i j⦄, (i,false) ∈ P.roles → (j,false) ∈ P.roles → P.B i = P.B j

lemma Spot.Mapped.uniform {e : FastLabel F X} {Q : Pattern (C.pivot e)}
    (h : S.Mapped D P e Q) (hu : P.Uniform) (hp : P.key ≠ 0) : Q.Uniform := by
  have hm {i j} (hi : (i,false) ∈ Q.roles) (hj : (j,false) ∈ Q.roles) : Q.B i ≤ Q.B j := by
    rw [h.roles] at hi hj
    have hs : Slack (scalar tiny (P.B i)*P.G S) (scalar tiny (P.B j)*P.G S) (P.G S) :=
      Slack.of_le (by rw [hu hi hj]) _
    have ht : Slack (scalar tiny (Q.B i)*Q.G D) (scalar tiny (Q.B j)*Q.G D) (Q.G D) :=
      (hs.adjust (h.leading hi).reverse (h.leading hj).reverse).scale h.common.1
    exact ht.scalar_le_of (Q.positive (h.new_key hp) h.basic)
  exact fun _ _ hi hj => le_antisymm (hm hi hj) (hm hj hi)

lemma Pattern.Uniform.nonzero (hu : P.Uniform) (hv : P.Valid)
    (hn : P.key ≠ 0) (ha : P.Quiet) (hi : (i,false) ∈ P.roles) : P.B i ≠ 0 := by
  obtain ⟨j,hj,hb⟩ := ha.exists_lateral hv hn
  rwa [hu hi hj]

end FastSector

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

lemma sorted (D₀ : h.Decreases P g l r) (hj : h.Centered P g l r false j)
    (hj' : h.Centered P g l r false j') (he : j < j') :
    P.B (i j') ≤ P.B (i j) := by
  refine role_chain (τ := true) hj.toPlay hj'.toPlay (fun u v => P.B (i v) ≤ P.B (i u))
    he ?_ (fun _ _ _ _ _ _ _ _ _ hu hv => hv.trans hu)
  intro u v hu _ hu' hv' hl hh
  rcases hh with hh | ⟨p,q,J⟩
  · exact W.in_order A W.table (hj.within hj' hu' hu) hv' hl hh
  exact D₀ _ _ _ _ J

theorem uniform (D₀ : h.Decreases P g l r) (hs : l+4 ≤ r) : P.Uniform := by
  have hm {d d'} (hd : (d,false) ∈ P.roles) (hd' : (d',false) ∈ P.roles) : P.B d' ≤ P.B d := by
    obtain ⟨j,hj,rfl,_⟩ := W.pick (t := l+1) hd (by omega) (by omega)
    obtain ⟨j',hj',rfl,_⟩ := W.pick (t := l+2) hd' (by omega) (by omega)
    exact W.sorted A D₀ (W.center ⟨hj,hd⟩ (by omega) (by omega) (by omega))
      (W.center ⟨hj',hd'⟩ (by omega) (by omega) (by omega)) (hj.before hj' le_rfl)
  exact fun _ _ hi hj => le_antisymm (hm hj hi) (hm hi hj)

end Sorting
end Node
end Hierarchy.Family

end STLC3
