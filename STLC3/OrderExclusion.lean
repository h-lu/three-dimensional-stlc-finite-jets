/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RadiusDirection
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


lemma Present.group_order (hj : h.Present g.val (g.val+1) j) (A : f.Scene b α μ R k) :
    HasOrder (h.groupCharge g) (priceOrder (h.groupCharge g)) ∧ 0 < priceOrder (h.groupCharge g) := by
  rw [← priceOrder_eq hj.group_price]
  exact ⟨(A.slot_order _).congr hj.group_price.symm,A.order_pos _⟩

def OffTable (h : f.Node a I) (C : Lens V) (g : Fin B) (Δ : Finset ℝ) :=
  h.Throughout C g (fun S => ∀ d ∈ Δ, priceOrder (h.groupCharge g) ≠ d*S.ordX)

lemma OffTable.slot (U : h.OffTable C g Δ) (hj : h.Present g.val (g.val+1) j)
    (hρ : ρ ∈ Icc (0:ℝ) 1) (hd : s ∈ Δ) :
    priceOrder (f.slotCharge j) ≠ s*(f.spot C j ρ).ordX := by
  rw [priceOrder_eq hj.group_price]
  exact U j hj ρ hρ s hd

namespace Zone
variable (Z : h.Zone P l r) (A : f.Scene b α μ R k)
    (hn : C.ε < 0)
include Z A hn

lemma single_order (hl : l ≤ g.val) (hr : p.val < r) (he : g < p)
    (hj : h.Present g.val (g.val+1) j) (hj' : h.Present p.val (p.val+1) j')
    (hρ : ρ ∈ Icc (0:ℝ) 1) (hσ : σ ∈ Icc (0:ℝ) 1)
    (hh : priceOrder (h.groupCharge g) = s*(f.spot C j ρ).ordX)
    (hu : priceOrder (h.groupCharge p) = s*(f.spot C j' σ).ordX) : False := by
  have hf := hj.extend hl (show g.val+1 ≤ r by omega)
  have hb := hj'.extend (show l ≤ p.val by omega) hr
  have hs := Z.point _ hf _ hρ
  have hd := Z.point _ hb _ hσ
  have hy := ((Z.trend hf hb (hj.before hj' he) hρ hσ).dx hn).weak
  have hx := hd.toBasic.x_order.ge hs.toBasic.x_order hy
  have ht := hj.group_order A
  have hz := ht.1.gt (hj'.group_order A).1 (h.earlier_charge he)
  have hp := pos_of_mul_pos_left (hh ▸ ht.2 : 0 < s * (f.spot C j ρ).ordX) hs.toBasic.xr.1.le
  rw [hh,hu] at hz
  exact hz.not_ge (mul_le_mul_of_nonneg_left hx hp.le)

end Zone
end Node
end Hierarchy.Family

end STLC3
