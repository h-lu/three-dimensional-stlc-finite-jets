/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SortGroup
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

namespace Individual.Leads
variable {J : Individual C i}

lemma curvature (hj : J.Leads S) (h : S.Report P) (hi : (i,false) ∈ P.roles) :
    scalar tiny (J.key.2:ℝ)*J.amount S -
      scalar tiny ((P.b:ℝ)-1)*(scalar tiny (P.B i)*P.G S) ≪ₐ P.G S := by
  by_cases hc : P.B i = 0
  · have hh := hj.common h hi
    rw [hc,show scalar tiny 0 = 0 from rfl,zero_mul,sub_zero] at hh
    rw [hc,show scalar tiny 0 = 0 from rfl,zero_mul,mul_zero,sub_zero]
    exact Faint.unit_mul (scalar_size _ _) hh
  rw [← (hj.powers h hi hc).2,Individual.b,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  exact (hj.common h hi).scaled_sub (scalar_size _ _)

end Individual.Leads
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


def entryAt (f : Family B D F i X univ K) (C : Lens V) (z : Fin n) :=
  f.slotCharge z*C.l₀ (i z) (f.spot C z 0)

namespace Comparison
variable (W : h.Comparison P g l r L Δ x j j' z) (A : f.Scene b α μ R k)
include W


lemma decreasing : Under (f.spot C z 0).x (f.spot C x 1).x :=
  (W.follows W.left.cell W.right.cell W.ordered (right_mem_Icc.mpr zero_le_one)
    (left_mem_Icc.mpr zero_le_one)).dx W.neg

lemma gl_pos : 0 < (P.G (f.spot C x 1)) :=
  P.positive W.nonzero (W.point W.left.cell (right_mem_Icc.mpr zero_le_one)).toBasic

lemma gs_pos : 0 < (P.G (f.spot C z 0)) :=
  P.positive W.nonzero (W.point W.right.cell (left_mem_Icc.mpr zero_le_one)).toBasic

include A

lemma d_pos : 0 < (amountAt f C x) := mul_pos (W.initial A).pos (W.initial A).positive
lemma e_pos : 0 < (entryAt f C z) := mul_pos (W.final A).pos (W.final A).positive

lemma radius (hg : (P.G (f.spot C x 1)) ≲ₐ M) (hd : (amountAt f C x) ≲ₐ M) : f.slotCharge x*(f.spot C x 1).x ≪ₐ M :=
  ((W.charge W.left.cell).1.mul_right _).faint (W.exit_minor A W.left W.start
    W.complete.before W.complete.first hg hd)

lemma large_size (U : h.Reads g J) (hg : (P.G (f.spot C x 1)) ≲ₐ M) (hd : (amountAt f C x) ≲ₐ M) :
    J.Size (f.spot C x 1) (f.slotCharge x) M :=
  ⟨(W.radius A hg hd).weak,((W.large U).bound (W.initial A).toReport W.left.mem).trans hg,hd⟩

end Comparison
end Node
end Hierarchy.Family

end STLC3
