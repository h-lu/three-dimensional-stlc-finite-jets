/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PressureGrid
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


variable {σ : ℝ} {Δ : Finset ℝ}


namespace Inward
variable (W : h.Inward P g l r) (A : f.Scene b α μ R k)
    {x z : Fin n} {M : Value tiny}
include W A


lemma height_drop (U : h.Grid C g l r L)
    (hj : h.Play P g l r false j) (hj' : h.Play P g l r false j')
    (he : j < j') (hρ : ρ ∈ Icc (0:ℝ) 1) (hσ : σ ∈ Icc (0:ℝ) 1)
    (hy : (f.spot C j' σ).y ≲ₐ (f.spot C j ρ).y)
    (hm : priceOrder (h.groupCharge g) ≤ L*(f.spot C j ρ).ordX ∨
      priceOrder (h.groupCharge g) ≤ L*(f.spot C j' σ).ordX)
    (hd : V.height (i j) ≤ L) (hl : V.height (i j') < V.height (i j)) :
    f.slotCharge j'*C.l₀ (i j') (f.spot C j' σ) ≪ₐ
      f.slotCharge j*C.l₀ (i j) (f.spot C j ρ) := by
  have hs := W.charged A hj.cell hj.mem hρ
  have ht := W.charged A hj'.cell hj'.mem hσ
  apply hs.price_drop ht (A.slot_order _) (A.slot_order _)
    ((W.charge hj.cell).trans (W.charge hj'.cell).symm) hy
  by_cases hi : 0 < V.height (i j')
  · exact W.grid_compare A U hj hj' he hρ hσ hi hm hd hl
  rw [Nat.eq_zero_of_not_pos hi,Nat.cast_zero,zero_mul]
  exact mul_pos (Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hl)) hs.toBasic.xr.1

lemma sharp_growth (hj : h.Play P g l r false j) (hj' : h.Play P g l r false j')
    (he : j < j') (hρ : ρ ∈ Icc (0:ℝ) 1) (hσ : σ ∈ Icc (0:ℝ) 1)
    (hx : (f.spot C j' σ).x ≪ₐ (f.spot C j ρ).x)
    (hi : 0 < V.height (i j')) (hh : V.height (i j) ≤ V.height (i j')) :
    f.slotCharge j*C.l₀ (i j) (f.spot C j ρ) ≪ₐ
      f.slotCharge j'*C.l₀ (i j') (f.spot C j' σ) := by
  have hs := W.charged A hj.cell hj.mem hρ
  have ht := W.charged A hj'.cell hj'.mem hσ
  apply ht.price_drop hs (A.slot_order _) (A.slot_order _)
    ((W.charge hj'.cell).trans (W.charge hj.cell).symm)
    ((W.follows hj.cell hj'.cell he hρ hσ).dy W.neg).weak
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) hs.toBasic.xr.1.le).trans_lt
    (mul_lt_mul_of_pos_left (ht.toBasic.x_order.gt hs.toBasic.x_order hx) (Nat.cast_pos.mpr hi))

end Inward
end Node
end Hierarchy.Family

end STLC3
