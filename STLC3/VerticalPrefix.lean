/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FiniteBills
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


lemma bill_tail (hj : h.Cell g l r j) : f.slotCharge j*f.span j ≲ₐ (f.spot C j 1).y := by
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hu := hj.present W.bound
  by_cases hi : Resting P (i j)
  · have L := W.zone.move.active _ hu
    have hs := W.zone.other j hu hi
    have hv := ((L.point 1 h₁).passive_price ⟨hs.1,hs.2 1 h₁⟩ (W.zone.move.level _ hu _ h₁)).1
    rw [← Record.time_eq C f j]
    exact hv.mul_bound L.short.weak
  rcases role_or hi false with hh|hh
  · have L := W.phase A hj hh
    have ht : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
    have ht' := Ioo_subset_Icc_self ht
    have hs := (L.lateral_time ht).mul_left (f.slotCharge j)
    rw [← Record.time_eq C f j]
    exact (hs.trans (L.lateral_price ht')).trans (below (L.basic _ ht').yp.le
      (L.y_rises W.neg ht').2)
  exact (f.earlier_cost le_rfl).trans (W.zone.prefY A hu hh h₁)

lemma vertical_prefix (hj : h.Centered P g l r false j) : f.bill j ≲ₐ (f.spot C j 1).y := by
  obtain ⟨x,hx,he⟩ := hj.earlier
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  apply bill_of_terms
  intro y hy hl
  rcases le_total y x with hh|hh
  · exact ((f.earlier_cost hh).trans (W.zone.prefY A (hx.cell.present W.bound) hx.mem h₁)).trans
      ((W.follows hx.cell hj.cell he h₁ h₁).dy W.neg).weak
  have hu := hx.cell.between hj.cell ⟨hh,hy⟩ hl
  rcases hy.eq_or_lt with rfl|hh'
  · exact W.bill_tail A hu
  exact (W.bill_tail A hu).trans ((W.follows hu hj.cell hh' h₁ h₁).dy W.neg).weak

end Inward
end Node
end Hierarchy.Family

end STLC3
