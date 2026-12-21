/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SpacedRepeat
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



lemma Centered.extend (hj : h.Centered P g l r τ j) (hl : c ≤ l) (hr : r ≤ e) :
    h.Centered P g c e τ j := by
  obtain ⟨x,hx,hxj⟩ := hj.earlier
  obtain ⟨y,hy,hjy⟩ := hj.later
  exact ⟨hj.toPlay.extend hl hr,⟨x,hx.extend hl hr,hxj⟩,⟨y,hy.extend hl hr,hjy⟩⟩

def Free (h : f.Node a I) (P : FastSector.Pattern C) (g : Fin B) (l r : ℕ) :=
  ∀ j, h.Centered P g l r false j → ∀ ρ ∈ Icc (0:ℝ) 1, ¬h.BigAt P g j ρ

def eventSpace (m N : ℕ) := spaced (43 * Fintype.card (Label m)) N

namespace Clear
variable (W : h.Clear P g l r)
variable (A : f.Scene b α μ R k)
include W A

variable {M : Value tiny} 
variable (D₀ : h.Split P g) (ha : P.Quiet) (hk : C.Room K 2) (hn : 0 < C.ε)
include D₀ ha hk hn
variable (hp : P.key ≠ 0) {x z : Fin n} {σ : ℝ}

include hp in
theorem event_free (hs : l + eventSpace m N ≤ r) :
    ∃ c, h.Clear P g c (c+N) ∧ h.Free P g c (c+N) := by
  by_contra! hn'
  have hf (c) (hl : l ≤ c) (hr : c+N ≤ r) :
      ∃ j, h.Event P g l r j ∧ h.Cell g c (c+N) j := by
    have hu := hn' c (W.shrink hl hr)
    unfold Free at hu
    push Not at hu
    obtain ⟨j,hj,ρ,hρ,he⟩ := hu
    exact ⟨j,W.event A D₀ ha hk hn (hj.extend hl hr) hρ he,hj.cell⟩
  obtain ⟨c,p,hc,he,hi⟩ := spaced_repeat i hs
    (fun c j => h.Event P g l r j ∧ h.Cell g c (c+N) j) hf
  have ho : StrictMono p := fun s t ht => (hc s).2.2.2.before (hc t).2.2.2 (he s t ht).le
  apply W.event_limit A D₀ ha hk hn hp ho (fun t => (hc t).2.2.1) hi
  intro s t ht
  have hl := (hc s).1.trans (Nat.le_add_right _ N)
  have hr := (he s t ht).trans_le ((Nat.le_add_right _ N).trans (hc t).2.1)
  obtain ⟨j,hj,_⟩ := W.cycle true hl hr
  exact ⟨j,hj.extend hl hr,(hc s).2.2.2.before hj.cell le_rfl,
    hj.cell.before (hc t).2.2.2 (he s t ht)⟩

end Clear
end Node
end Hierarchy.Family

end STLC3
