/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TurnGrowth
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

omit D₀ hk in
lemma entry_torque (J : h.Complete P g l r false x j j' z)
    (hg : P.G (f.spot C j 0) ≲ₐ M) (hr : h.groupCharge g*(f.spot C j 0).x ≲ₐ M) :
    Slack ((f.spot C j 0).torque P (i j)) ((f.spot C j 0).radialCost C (i x) (f.slotCharge x)) M := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hu := fee_small U J.start h₀ hg hr
  have he := W.entry_estimate A ha J.left J.path.start J.before J.first hg hr hu.weak
  have ht := W.turn_out A J.left.cell J.start.cell J.left.mem J.start.mem J.before J.first
  apply (Spot.entry_pos hn ht.price he.2).adjust _ (by rw [sub_self]; exact no_cost _)
  rw [Spot.entryTerm,add_sub_cancel_left]
  exact Faint.unit_mul (((f.spot C j 0).ax_size _).sub (scalar_size _ _)) hu

omit D₀ hk in
lemma exit_torque (J : h.Complete P g l r false x j j' z)
    (hg : P.G (f.spot C j' 1) ≲ₐ M) (hr : h.groupCharge g*(f.spot C j' 1).x ≪ₐ M) :
    Slack 0 ((f.spot C j' 1).torque P (i j')) M := by
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hu := fee_small U J.stop h₁ hg hr.weak
  have he := W.exit_estimate A ha J.path.stop J.right J.after J.last hg hr.weak hu.weak
  have ht := W.turn_in A J.stop.cell J.right.cell J.stop.mem J.right.mem J.after J.last
  apply (Spot.exit_pos hn ht.price he.2).adjust
  · rw [sub_zero]
    exact Faint.unit_mul ((scalar_size _ _).add ((f.spot C j' 1).ax_size _)) hu
  rw [add_sub_cancel_left]
  exact Faint.unit_mul ((f.spot C j' 1).ay_size _) ((W.radius_cost J.right _).1.faint hr)

lemma whole_formula (J : h.Complete P g l r false x j j' z)
    (hg : P.G (f.spot C j 0) ≲ₐ M) (hr : h.groupCharge g*(f.spot C j 0).x ≲ₐ M) :
    P.coefY*(f.slotCharge z*C.d₀ (i z) (f.spot C j 0))+(f.spot C j' 1).torque P (i j) -
      (P.coefY*(f.slotCharge x*C.d₀ (i x) (f.spot C j 0))+(f.spot C j 0).torque P (i j)) ≪ₐ M := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hx := W.v_fixed A J.path h₀ h₁
  have hg' := (W.v_down A hn J.path h₁).weak.trans hg
  have hr' := (hx.lower.mul_left _).trans hr
  have ht := W.turn_out A J.left.cell J.start.cell J.left.mem J.start.mem J.before J.first
  have hu := W.turn_in A J.stop.cell J.right.cell J.stop.mem J.right.mem J.after J.last
  have hl := ht.lateral_price ha hg ((W.radius_cost J.left _).1.trans hr)
    (fee_small U J.start h₀ hg hr).weak
  have he := hu.lateral_price ha hg' ((W.radius_cost J.right _).1.trans hr')
    (fee_small U J.stop h₁ hg' hr').weak
  have hd : f.slotCharge z*C.d₀ (i z) (f.spot C j' 1) ∼ₐ
      f.slotCharge z*C.d₀ (i z) (f.spot C j 0) :=
    (hx.symm.div (equivalent_self _)).mul_left _
  exact (W.steady_thread A D₀ ha hk hn U J.start J.stop J.path hg hr).turns
    (W.reads A D₀ ha hk hn U J.start h₀ hg hr) hl
      (he.step (hd.sub_small ((W.radius_cost J.right _).1.trans hr)))

end Clear
end Node
end Hierarchy.Family

end STLC3
