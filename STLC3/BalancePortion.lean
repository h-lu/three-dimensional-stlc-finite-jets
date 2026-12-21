/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SegmentBalance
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
variable (D₀ : h.Split P g) (ha : P.Quiet) (hk : C.Room K 2) (hn : 0 < C.ε)
include D₀ ha hk hn
variable (hp : P.key ≠ 0) {x z : Fin n} {σ : ℝ}

lemma out_integral (hj : h.Centered P g l r false j)
    (hg : P.G (f.spot C j 0) ≲ₐ M) (hr : h.groupCharge g*(f.spot C j 0).x ≲ₐ M) :
    P.offset (i j) (f.slotCharge j) (f.spot C j 0) -
      P.offset (i j) (f.slotCharge j) (f.spot C j 1) ≪ₐ M := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have L := W.phase A hj.cell hj.mem
  have hu (u) (hh : u ∈ Icc (0:ℝ) 1) : P.G (f.spot C j u) ≲ₐ M :=
    (L.profile_compare hh h₀ (below (L.basic _ hh).yp.le (L.y_falls hn hh).2)).trans hg
  have hv (u) (hh : u ∈ Icc (0:ℝ) 1) : h.groupCharge g*(f.spot C j u).x ≲ₐ M :=
    ((L.fix_x hh h₀).upper.mul_left _).trans hr
  exact L.integral hu (fun _ hw => W.outward A D₀ ha hk hn hj hw (hu _ hw) (hv _ hw))
    h₀ h₁ (((f.spot C j 1).p_small C).trans
      (W.outbound A D₀ ha hk hn hj h₁ (hu _ h₁) (hv _ h₁)).1)

include hp in
lemma v_step (hj : h.Centered P g l r false j)
    (hs : (f.spot C j 0).FullProfile P (h.groupCharge g) M)
    (hd : (f.spot C j 1).FullProfile P (h.groupCharge g) M) :
    (f.spot C j 0).Descent (f.spot C j 1) P M ∧
    ((f.spot C j 1).nonpositive P M →
      (f.spot C j 0).balance P - (f.spot C j 1).balance P ≪ₐ M →
      f.slotCharge j*C.l₀ (i j) (f.spot C j 0) -
        f.slotCharge j*C.l₀ (i j) (f.spot C j 1) ≪ₐ M) := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have L := W.phase A hj.cell hj.mem
  exact Spot.vertical_balance (W.charged A hj.cell hj.mem h₀) (W.charged A hj.cell hj.mem h₁)
    (L.fix_x h₁ h₀) (L.y_falls hn h₀).1 hp ha (A.slot_order _) (A.order_pos _) hs.main hd.main
    (((W.charge hj.cell).1.mul_right _).faint hs.minor)
    (W.outward A D₀ ha hk hn hj h₀ hs.main.1 hs.minor.weak)
    (W.outbound A D₀ ha hk hn hj h₀ hs.main.1 hs.minor.weak).2
    (W.outbound A D₀ ha hk hn hj h₁ hd.main.1 hd.minor.weak).2
    (W.out_integral A D₀ ha hk hn hj hs.main.1 hs.minor.weak)

end Clear
end Node
end Hierarchy.Family

end STLC3
