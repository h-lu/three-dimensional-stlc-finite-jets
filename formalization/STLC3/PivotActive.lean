/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PivotArea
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


variable {d₀ : FastLabel F X} {S : Spot} {V' : View H} {C' : Lens V'}
    {P' : FastSector.Pattern (C.pivot d₀)} {σ : ℝ}


namespace Tested
variable (U : h.Tested V Ξ l r) (Z : h.Zone P c o)
    (hl : l ≤ c) (hr : o ≤ r) (ha : P.Quiet) (hn : C.ε < 0)
    (hd : (d₀.val,true) ∈ P.roles)
    (hh : P'.roles = P.roles)
    (hp : ∀ Q, h.Inside l r Q → P'.Leads (V.rad Q) (V.width Q))
include U Z hl hr ha hn hd hh hp


lemma passive (hj : h.Present (c+1) o j) (hs : Resting P' (i j)) :
    (f.leg (C.pivot d₀) j).SClass (V.pivot d₀) (i j) := by
  have ht := hj.extend (Nat.le_succ _) le_rfl
  have hc := ht.extend hl hr
  have he : Resting P (i j) := by
    unfold Resting at hs
    rwa [hh] at hs
  have hv := Z.other _ ht he
  apply Spot.Passive.leg
  intro ρ hρ
  have hu := U.mapped Z hl hr ha hn hd hh hp hj hρ
  exact hu.passive_new (i := i j) ⟨hv.1,hv.2 _ hρ⟩
    (U.side_split _ _ (hc.slice U.stable.bound hρ) (Record.x ..).symm
      (Record.y f Z.valid.flip ..).symm) hu.size_x hu.y_eq.size

lemma classes (hj : h.Present (c+1) o j) :
    (f.leg (C.pivot d₀) j).HClass (V.pivot d₀) (i j) ∨
      (∃ n, (f.leg (C.pivot d₀) j).VClass (V.pivot d₀) (i j) n) ∨
      (f.leg (C.pivot d₀) j).SClass (V.pivot d₀) (i j) := by
  have ht := fun ρ hρ => (U.mapped Z hl hr ha hn hd hh hp hj (ρ := ρ) hρ).report
  by_cases hu : (i j,true) ∈ P'.roles
  · exact .inl (Spot.Radial.leg fun _ hρ => (ht _ hρ).horizontal hu)
  by_cases hv : (i j,false) ∈ P'.roles
  · exact .inr (.inl ⟨_,Spot.Lateral.leg fun _ hρ => (ht _ hρ).lateral hv⟩)
  exact .inr (.inr (U.passive Z hl hr ha hn hd hh hp hj ⟨hu,hv⟩))

lemma active (A : f.Scene b α μ R k) (hc : f.Common) (hj : h.Present (c+1) o j) :
    (f.leg (C.pivot d₀) j).Active (C.pivot d₀) (i j) f.baseCharge (f.slotCharge j) := by
  have hq := hj.extend (Nat.le_succ _) le_rfl
  have ht := hq.extend hl hr
  have hm := fun ρ hρ => U.mapped Z hl hr ha hn hd hh hp hj (ρ := ρ) hρ
  refine ⟨Record.motion _ hj.2 (fun _ hρ => (hm _ hρ).basic),?_⟩
  intro ρ hρ
  apply (hm _ hρ).active ((Z.move.active _ hq).point _ hρ) (Z.move.level _ hq _ hρ)
    _ (Record.paid _ hj.2 hρ) (U.stable.crossing_other A C _ ht hρ)
  · obtain ⟨t,hs⟩ := U.stable.uniform_other A hc (C.pivot d₀)
    obtain ⟨g,hg,hg',_⟩ := hj.group Z.bound
    obtain ⟨y,hy⟩ := h.letter g (Z.members _ hd)
    have he := Present.index (h := h) y hg hg'
    apply Scale.same_sign (hs _ (he.extend (by omega) hr) _ hρ) _ (hs _ ht _ hρ)
    rw [hy]
    exact (U.mapped Z hl hr ha hn hd hh hp he hρ).basic.reference _
  intro hu
  by_contra hh'
  exact hu (Z.other _ hq (not_or.mp hh')).1

end Tested
end Node
end Hierarchy.Family

end STLC3
