/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ClearReturn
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

namespace Spot
variable {S D : Spot}

open Monom
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}


lemma Report.short (h : S.Report P) (hv : P.Valid) (hi : (i,false) ∈ P.roles)
    (he : S.y ≪ₐ S.x^(V.height i + 1)) : C.l₀ i S ≪ₐ S.x := by
  rw [pow_succ'] at he
  exact (hv.l_size hi S).1.faint (he.div (pow_ne_zero _ h.xp.ne'))

lemma Report.tall (h : S.Report P) (hv : P.Valid) (hi : (i,false) ∈ P.roles)
    (he : S.x^(V.height i + 1) ≪ₐ S.y) : S.x ≪ₐ C.l₀ i S := by
  rw [pow_succ'] at he
  have hn := pow_ne_zero (V.height i) h.xp.ne'
  have hh := (hv.l_size hi S).2.mul_right (S.x^V.height i)
  rw [div_mul_cancel₀ _ hn] at hh
  exact (he.trans hh).cancel hn
end Spot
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



def Throughout (h : f.Node a I) (C : Lens V) (g : Fin B) (U : Spot → Prop) :=
  ∀ j, h.Present g.val (g.val+1) j → ∀ ρ ∈ Icc (0:ℝ) 1, U (f.spot C j ρ)

def Split (h : f.Node a I) (P : FastSector.Pattern C) (g : Fin B) :=
  ∀ d, (d,false) ∈ P.roles →
    h.Throughout C g (fun S => C.l₀ d S ≪ₐ S.x) ∨
    h.Throughout C g (fun S => S.x ≪ₐ C.l₀ d S)

theorem SeparatedPowers.split_cost (U : h.SeparatedPowers V Ξ l r)
    (W : h.Stable V Ξ l r) (hi : H.Includes Ξ)
    (Z : h.Zone P g.val (g.val+1)) (hl : l ≤ g.val) (hr : g.val < r) : h.Split P g := by
  intro d hd
  obtain ⟨x,_⟩ := h.letter g (Z.members _ hd)
  have hj := Present.index (h := h) x (le_refl g.val) (Nat.lt_succ_self _)
  have hv := (Z.point _ hj 0 (left_mem_Icc.mpr zero_le_one)).lateral hd
  rcases W.either U.between (hi.high _ _ _ hv.1) with he|he
  · right
    intro y hy ρ hρ
    apply (Z.point _ hy _ hρ).tall Z.valid hd
    rw [Record.x,Record.y f Z.valid.flip]
    exact he _ ((hy.extend hl hr).slice W.bound hρ)
  left
  intro y hy ρ hρ
  apply (Z.point _ hy _ hρ).short Z.valid hd
  rw [Record.x,Record.y f Z.valid.flip]
  exact he _ ((hy.extend hl hr).slice W.bound hρ)

end Node
end Hierarchy.Family

end STLC3
