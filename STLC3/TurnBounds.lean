/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ExitScale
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

namespace Clear
variable (W : h.Clear P g l r)
variable (A : f.Scene b α μ R k)
include W A

variable {M : Value tiny} 

theorem exit_upper (ha : P.Quiet) (hn : 0 < C.ε) (hj : h.Play P g l r false j)
    (hj' : h.Play P g l r true j') (he : j < j') (hh : Gap f P j j')
    (hg : P.G (f.spot C j 1) ≲ₐ M)
    (hr : h.groupCharge g*(f.spot C j 1).x ≲ₐ M) :
    f.slotCharge j*C.l₀ (i j) (f.spot C j 1) ≲ₐ M := by
  by_contra hm
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hd := (smaller hm).weak
  have hw := W.exit_estimate A ha hj hj' he hh (hg.trans hd) (hr.trans hd) (same _)
  have hu := Spot.exit_pos hn ((W.charge hj'.cell).trans (W.charge hj.cell).symm) hw.2
  exact hm (Spot.exit_upper (W.charged A hj.cell hj.mem h₁) (A.order_pos _) hg
    ((W.radius_cost hj' _).1.trans hr) hu)

theorem exit_lower (ha : P.Quiet) (hn : C.ε < 0) (hj : h.Play P g l r false j)
    (hj' : h.Play P g l r true j') (he : j < j') (hh : Gap f P j j')
    (hg : P.G (f.spot C j 1) ≲ₐ M)
    (hm : f.slotCharge j*C.l₀ (i j) (f.spot C j 1) ≲ₐ M) :
    h.groupCharge g*(f.spot C j 1).x ≲ₐ M := by
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  apply (W.radius_cost hj' _).2.trans
  by_contra hr
  have hd := (smaller hr).weak
  have hw := W.exit_estimate A ha hj hj' he hh (hg.trans hd) (W.radius_cost hj' _).2 (hm.trans hd)
  have hu := Spot.exit_neg hn ((W.charge hj'.cell).trans (W.charge hj.cell).symm) hw.2
  exact hr (Spot.exit_lower (W.point hj.cell h₁) W.zone.valid hj'.mem (f.slotCharge_pos _)
    (A.order_pos _) hg hm hu)

end Clear
end Node
end Hierarchy.Family

end STLC3
