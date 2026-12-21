/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PivotActive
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

structure Alignment (h : f.Node a I) (P : FastSector.Pattern C) (g : Fin B)
    (d₀ : FastLabel F X) (P' : FastSector.Pattern (C.pivot d₀)) : Prop where
  zone : h.Zone P' g.val (g.val+1)
  roles : P'.roles = P.roles
  mapped : ∀ j, h.Present g.val (g.val+1) j → ∀ ρ ∈ Icc (0:ℝ) 1,
    (f.spot C j ρ).Mapped (f.spot (C.pivot d₀) j ρ) P d₀ P'
  first : ∀ i, (support ((C.pivot d₀).G i)).Nonempty →
    ∃ a ∈ front (support ((C.pivot d₀).G i)), ∀ j, h.Present g.val (g.val+1) j →
      ∀ ρ ∈ Icc (0:ℝ) 1, First (support ((C.pivot d₀).G i)) a
        (f.spot (C.pivot d₀) j ρ).x (f.spot (C.pivot d₀) j ρ).y

namespace Tested
variable (U : h.Tested V Ξ l r)
include U

lemma align (Z : h.Zone P c o) (hl : l ≤ c) (hr : o ≤ r) (ha : P.Quiet) (hn : C.ε < 0)
    (A : f.Scene b α μ R k) (hc : f.Common) (hg : c < g.val) (ho : g.val < o)
    (hd : (d₀.val,true) ∈ P.roles) :
    ∃ P' : FastSector.Pattern (C.pivot d₀), h.Alignment P g d₀ P' := by
  obtain ⟨P',hh,hp⟩ := U.pattern (C.pivot d₀) P.roles
  let p := g.val
  have he : ∀ j, h.Present p (p+1) j → h.Present (c+1) o j :=
    fun _ hj => hj.extend hg ho
  have hm := fun j hj ρ hρ =>
    U.mapped Z hl hr ha hn hd hh hp (he j hj) (ρ := ρ) hρ
  obtain ⟨y,_⟩ := h.letter g (Z.members _ hd)
  have hy := Present.index (h := h) y (l := p) (r := p+1) le_rfl (by dsimp [p]; omega)
  have hv := (hm _ hy 0 (left_mem_Icc.mpr zero_le_one)).approval
  refine ⟨P',⟨Nat.lt_succ_self _,g.isLt,hv,?_,⟨?_,?_,?_⟩,?_,?_⟩,hh,hm,?_⟩
  · intro d h
    rw [hh] at h
    exact Z.members _ h
  · exact fun _ hj => U.active Z hl hr ha hn hd hh hp A hc (he _ hj)
  · exact fun _ hj _ hρ => (hm _ hj _ hρ).low
      (Z.move.level _ (hj.extend hg.le ho) _ hρ)
  · exact fun _ hj => U.classes Z hl hr ha hn hd hh hp (he _ hj)
  · exact fun _ hj _ hρ => (hm _ hj _ hρ).report
  · exact fun _ hj => U.passive Z hl hr ha hn hd hh hp (he _ hj)
  intro d hu
  obtain ⟨a,ht,hs⟩ := U.stable.monomial U.between
    (((C.pivot d₀).trace_subset d).trans U.traces) hu
  refine ⟨a,ht,?_⟩
  intro j hj ρ hρ
  have hf := hs _ ((hj.extend (hl.trans hg.le) (ho.trans_le hr)).slice U.stable.bound hρ)
  rw [← Record.x f C,← Record.y f Z.valid.flip] at hf
  exact hf.congr (hm _ hj _ hρ).size_x.symm (hm _ hj _ hρ).y_eq.size.symm

end Tested
end Node
end Hierarchy.Family

end STLC3
