/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PressureOrder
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


lemma ord_floor (hj : h.Play P g l r false j) (hρ : ρ ∈ Icc (0:ℝ) 1) (hi : 0 < V.height (i j)) :
    (f.spot C j ρ).ordX ≤ priceOrder (h.groupCharge g) := by
  rw [← priceOrder_eq (W.charge hj.cell)]
  exact (W.charged A hj.cell hj.mem hρ).order_floor (A.slot_order _) hi
    ((W.phase A hj.cell hj.mem).lateral_price hρ)

lemma pressure {d : ℤ} {b' : ℕ} (hj : h.Play P g l r false j) (hρ : ρ ∈ Icc (0:ℝ) 1)
    (ho : HasOrder M ((d:ℝ)*(f.spot C j ρ).ordX+b'*(f.spot C j ρ).ordY))
    (hu : pressureBound d b' (V.height (i j)) ≤ L)
    (hm : h.groupCharge g*(f.spot C j ρ).x ≪ₐ f.slotCharge j*C.l₀ (i j) (f.spot C j ρ))
    (hg : M ≲ₐ f.slotCharge j*C.l₀ (i j) (f.spot C j ρ)) :
    priceOrder (h.groupCharge g) ≤ L*(f.spot C j ρ).ordX := by
  have ht := (((W.charge hj.cell).1.mul_right _).faint hm).remove_left (f.slotCharge_pos j).ne'
  rw [← priceOrder_eq (W.charge hj.cell)]
  exact (W.charged A hj.cell hj.mem hρ).pressure (A.slot_order _) ho hu ht hg

lemma pressure_common (hj : h.Centered P g l r false j) (hρ : ρ ∈ Icc (0:ℝ) 1)
    (hu : pressureBound P.a P.b (V.height (i j)) ≤ L)
    (hg : P.G (f.spot C j ρ) ≲ₐ f.slotCharge j*C.l₀ (i j) (f.spot C j ρ)) :
    priceOrder (h.groupCharge g) ≤ L*(f.spot C j ρ).ordX :=
  W.pressure A hj.toPlay hρ ((W.point hj.cell hρ).toBasic.profile_order W.nonzero) hu
    (W.minor A hj hρ hg (same _)) hg

lemma grid_compare (U : h.Grid C g l r L)
    (hj : h.Play P g l r false j) (hj' : h.Play P g l r false j')
    (he : j < j') (hρ : ρ ∈ Icc (0:ℝ) 1) (hσ : σ ∈ Icc (0:ℝ) 1)
    (hi : 0 < V.height (i j'))
    (hm : priceOrder (h.groupCharge g) ≤ L*(f.spot C j ρ).ordX ∨
      priceOrder (h.groupCharge g) ≤ L*(f.spot C j' σ).ordX)
    (hd : c ≤ L) (hl : e < c) : (e:ℝ)*(f.spot C j' σ).ordX < c*(f.spot C j ρ).ordX := by
  have ht := W.follows hj.cell hj'.cell he hρ hσ
  have hx := (W.point hj'.cell hσ).toBasic.x_order.ge
    (W.point hj.cell hρ).toBasic.x_order (ht.dx W.neg).weak
  exact radius_strict hx (hm.elim (fun h => h.trans
    (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))) id)
    (U j j' hj.cell hj'.cell he ρ hρ σ hσ (W.ord_floor A hj' hσ hi)) hd hl

end Inward
end Node
end Hierarchy.Family

end STLC3
