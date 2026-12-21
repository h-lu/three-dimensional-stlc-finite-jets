/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RadialPathStep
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


structure Play (h : f.Node a I) (P : FastSector.Pattern C) (g : Fin B) (l r : ℕ)
    (τ : Bool) (j : Fin n) : Prop where
  cell : h.Cell g l r j
  mem : (i j,τ) ∈ P.roles

lemma Play.extend (hj : h.Play P g l r τ j) (hl : c ≤ l) (hr : r ≤ e) :
    h.Play P g c e τ j := ⟨hj.cell.extend hl hr,hj.mem⟩

lemma Play.active (hj : h.Play P g l r τ j) : ¬Resting P (i j) := Resting.excludes hj.mem

structure Thread (h : f.Node a I) (P : FastSector.Pattern C) (g : Fin B) (l r : ℕ)
    (τ : Bool) (j j' : Fin n) : Prop where
  start : h.Play P g l r τ j
  stop : h.Play P g l r τ j'
  order : j ≤ j'
  inside : ∀ y ∈ Icc j j', f.Live y → ¬Resting P (i y) → (i y,τ) ∈ P.roles

lemma Play.single (hj : h.Play P g l r τ j) : h.Thread P g l r τ j j :=
  ⟨hj,hj,le_rfl,fun _ hy _ _ => le_antisymm hy.2 hy.1 ▸ hj.mem⟩

end Node
end Hierarchy.Family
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

namespace Thread
variable (J : h.Thread P g l r τ j j') {x z : Fin n}
include J


lemma play (hy : y ∈ Icc j j') (hl : f.Live y) (he : ¬Resting P (i y)) :
    h.Play P g l r τ y := ⟨J.start.cell.between J.stop.cell hy hl,J.inside _ hy hl he⟩

lemma piece (hx : x ∈ Icc j j') (hz : z ∈ Icc j j') (he : x ≤ z)
    (hf : h.Play P g l r τ x) (hg : h.Play P g l r τ z) : h.Thread P g l r τ x z :=
  ⟨hf,hg,he,fun _ hy => J.inside _ ⟨hx.1.trans hy.1,hy.2.trans hz.2⟩⟩

lemma chain (U : Fin n → Fin n → Prop) (hlt : j < j')
    (step : ∀ x z, x ∈ Icc j j' → z ∈ Icc j j' → h.Play P g l r τ x →
      h.Play P g l r τ z → x < z → Gap f P x z → U x z)
    (combine : ∀ x y z, x ∈ Icc j j' → z ∈ Icc j j' → y ∈ Ioo x z →
      h.Play P g l r τ x → h.Play P g l r τ y → h.Play P g l r τ z →
      U x y → U y z → U x z) : U j j' := by
  let Q := fun x z => h.Play P g l r τ x → h.Play P g l r τ z → U x z
  suffices Q j j' from this J.start J.stop
  refine interval_induction Q _ _ ?_ hlt
  intro x z hx hz he ih hf hg
  by_cases hh : ∃ y ∈ Ioo x z, f.Live y ∧ ¬Resting P (i y)
  · obtain ⟨y,hy,hl,hn⟩ := hh
    have hm := J.play ⟨hx.1.trans hy.1.le,hy.2.le.trans hz.2⟩ hl hn
    exact combine _ _ _ hx hz hy hf hm hg ((ih _ hy).1 hf hm) ((ih _ hy).2 hm hg)
  exact step _ _ hx hz hf hg he fun y hy hl => Classical.byContradiction fun hn => hh ⟨y,hy,hl,hn⟩

end Thread
end Node
end Hierarchy.Family

end STLC3
