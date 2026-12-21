/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ThreadBalance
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

include hp in
lemma begin_balance (J : h.Complete P g l r false x j j' z)
    (hs : (f.spot C j 0).FullProfile P (h.groupCharge g) M) :
    Slack ((f.spot C j 0).balance P) 0 M := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have ht := W.turn_out A J.left.cell J.start.cell J.left.mem J.start.mem J.before J.first
  have hm := W.outward A D₀ ha hk hn J.start h₀ hs.main.1 hs.minor.weak
  have he := W.entry_estimate A ha J.left J.path.start J.before J.first hs.main.1 hs.minor.weak hm
  exact ht.start_balance ha hp (A.slot_order _) hs.main
    ((W.radius_cost J.left _).1.faint hs.minor) hm (Spot.entry_pos hn ht.price he.2)

lemma finish_balance (J : h.Complete P g l r false x j j' z)
    (hd : (f.spot C j' 1).FullProfile P (h.groupCharge g) M) :
    Slack 0 ((f.spot C j' 1).balance P) M ∧ (f.spot C j' 1).nonpositive P M := by
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have ht := W.turn_in A J.stop.cell J.right.cell J.stop.mem J.right.mem J.after J.last
  have hm := W.outward A D₀ ha hk hn J.stop h₁ hd.main.1 hd.minor.weak
  have he := W.exit_estimate A ha J.path.stop J.right J.after J.last hd.main.1 hd.minor.weak hm
  have hu := (W.radius_cost J.right _).1.faint hd.minor
  have hb := ht.stop_balance ha (A.order_pos _) hd.main.1 hu hm (Spot.exit_pos hn ht.price he.2)
  exact ⟨hb,fun h => Spot.balance_neg h
    ((ht.lateral_price ha hd.main.1 hu.weak hm).resume hu) hb⟩

end Clear
end Node
end Hierarchy.Family

end STLC3
