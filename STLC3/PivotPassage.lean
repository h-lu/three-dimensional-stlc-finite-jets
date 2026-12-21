/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PivotCycles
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

variable {x z : Fin n}

lemma Alignment.play (U : h.Alignment P g d₀ P') (hj : h.Play P g l r τ j) :
    h.Play P' g l r τ j := ⟨hj.cell,U.roles.symm ▸ hj.mem⟩

lemma Alignment.complete (U : h.Alignment P g d₀ P') (J : h.Complete P g l r τ x j j' z) :
    h.Complete P' g l r τ x j j' z := by
  refine ⟨U.play J.left,U.play J.right,⟨U.play J.path.start,U.play J.path.stop,J.path.order,?_⟩,
    J.before,J.after,?_,?_⟩
  · intro y hy hv ht
    unfold Resting at ht
    rw [U.roles] at ht ⊢
    exact J.path.inside _ hy hv ht
  · unfold Gap Resting
    rw [U.roles]
    exact J.first
  unfold Gap Resting
  rw [U.roles]
  exact J.last

structure Passage (h : f.Node a I) (P : FastSector.Pattern C) (g : Fin B)
    (l r : ℕ) (x j j' z : Fin n) : Prop extends h.Clear P g l r where
  neg : C.ε < 0
  complete : h.Complete P g l r true x j j' z
  reference : i j = V.ref.val
  first : ∀ i, (support (C.G i)).Nonempty →
    ∃ a ∈ front (support (C.G i)), ∀ y, h.Present g.val (g.val+1) y →
      ∀ ρ ∈ Icc (0:ℝ) 1, First (support (C.G i)) a
        (f.spot C y ρ).x (f.spot C y ρ).y

theorem Aligned.passage (U : h.Aligned P g l r) (W : h.Clear P g l r) (hn : C.ε < 0)
    (J : h.Complete P g l r true x j j' z) :
    ∃ (d : FastLabel F X) (P' : FastSector.Pattern (C.pivot d)),
      i j = d.val ∧ h.Alignment P g d P' ∧ h.Passage P' g l r x j j' z := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hj := J.path.start
  have ha := (W.zone.move.active _ (hj.cell.present W.bound)).point _ h₀
  let d : FastLabel F X := ⟨i j,ha.plane ((W.point hj.cell h₀).horizontal hj.mem).1⟩
  obtain ⟨P',hp,hc⟩ := U d hj.mem
  exact ⟨d,P',rfl,hp,hc,hn,hp.complete J,rfl,hp.first⟩

end Node
end Hierarchy.Family

end STLC3
