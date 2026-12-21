/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SteadyBalance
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
variable (U : h.Free P g l r)
include U


omit W A D₀ ha hk hn in
lemma fee_small (hj : h.Centered P g l r false j) (hρ : ρ ∈ Icc (0:ℝ) 1)
    (hg : P.G (f.spot C j ρ) ≲ₐ M) (hr : h.groupCharge g*(f.spot C j ρ).x ≲ₐ M) :
    f.slotCharge j*C.l₀ (i j) (f.spot C j ρ) ≪ₐ M :=
  (smaller (U _ hj _ hρ)).trans (hg.add hr)

lemma reads (hj : h.Centered P g l r false j) (hρ : ρ ∈ Icc (0:ℝ) 1)
    (hg : P.G (f.spot C j ρ) ≲ₐ M) (hr : h.groupCharge g*(f.spot C j ρ).x ≲ₐ M) :
    (f.spot C j ρ).Reads P M (P.B (i j)) :=
  Spot.read_of_small (W.outbound A D₀ ha hk hn hj hρ hg hr).2 (fee_small U hj hρ hg hr)

lemma steady_leg (hj : h.Centered P g l r false j)
    (hg : P.G (f.spot C j 0) ≲ₐ M) (hr : h.groupCharge g*(f.spot C j 0).x ≲ₐ M) :
    (f.spot C j 0).Steady (f.spot C j 1) P M := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have L := W.phase A hj.cell hj.mem
  have hu := L.profile_compare h₁ h₀ (below (L.basic _ h₁).yp.le (L.y_falls hn h₁).2)
  have hg' := hu.trans hg
  have hr' := ((L.fix_x h₁ h₀).upper.mul_left _).trans hr
  apply Spot.read_steady (W.reads A D₀ ha hk hn U hj h₀ hg hr)
    (W.reads A D₀ ha hk hn U hj h₁ hg' hr') hu
  have he := Spot.balance_step (W.outbound A D₀ ha hk hn hj h₀ hg hr).2
    (W.outbound A D₀ ha hk hn hj h₁ hg' hr').2 (W.out_integral A D₀ ha hk hn hj hg hr)
  exact he.resume (Faint.unit_mul (scalar_size _ _)
    ((fee_small U hj h₀ hg hr).sub (fee_small U hj h₁ hg' hr')))

end Clear
end Node
end Hierarchy.Family

end STLC3
