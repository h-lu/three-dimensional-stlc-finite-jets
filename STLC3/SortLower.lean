/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SortThreshold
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


lemma exit_floor (hx : h.Play P g l r false x) (hj : h.Play P g l r true j)
    (he : x < j) (hh : Gap f P x j) (ha : 0 < (P.a:ℝ)*P.B (i x)) :
    scalar tiny (threshold L ((P.a:ℝ)*P.B (i x)))*P.G (f.spot C x 1) ≤ amountAt f C x := by
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hv := W.charged A hx.cell hx.mem h₁
  apply hv.cost_lower (P.positive W.nonzero hv.toBasic) ha (W.data.height _)
    _ (A.order_pos x) (fun _ => W.left_cost A hx hj he hh)
  intro hg
  rw [priceOrder_eq (W.charge hx.cell)]
  exact W.pressure A hx h₁ (hv.profile_order W.nonzero) (W.data.common _)
    (W.exit_minor A hx hj he hh hg (same _)) hg

lemma entry_floor (hj : h.Play P g l r true j) (hx : h.Play P g l r false x)
    (he : j < x) (hh : Gap f P j x) (ha : (P.a:ℝ)*P.B (i x) < 0) :
    scalar tiny (threshold L (-((P.a:ℝ)*P.B (i x))))*P.G (f.spot C x 0) ≤ entryAt f C x := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hv := W.charged A hx.cell hx.mem h₀
  apply hv.cost_lower (P.positive W.nonzero hv.toBasic) (neg_pos.mpr ha) (W.data.height _)
    _ (A.order_pos x) (fun _ => W.right_cost A hj hx he hh)
  intro hg
  rw [priceOrder_eq (W.charge hx.cell)]
  exact W.pressure A hx h₀ (hv.profile_order W.nonzero) (W.data.common _)
    (W.entry_minor A hj hx he hh hg (same _)) hg

end Sorting
end Node
end Hierarchy.Family

end STLC3
