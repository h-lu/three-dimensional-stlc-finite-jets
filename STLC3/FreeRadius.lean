/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FreeTurns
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

variable (hw : C.Room K P.spread)
include hp hw

lemma free_radius (J : h.Complete P g l r false x j j' z) :
    h.groupCharge g*(f.spot C j 0).x ≪ₐ P.G (f.spot C j 0) := by
  apply smaller
  intro hg
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hh := W.point J.start.cell h₀
  have ht := mul_pos (f.slotCharge_pos x) (hh.weight W.zone.valid J.left.mem)
  have hm := mul_pos (f.slotCharge_pos z) (hh.weight W.zone.valid J.right.mem)
  have hc := Spot.radial_growth hh W.zone.valid J.left.mem J.right.mem hw
    (f.slotCharge_pos _) (f.slot_spread J.order)
  refine Spot.overspend (ha.degree W.zone.valid hp) ht hm (W.radius_cost J.right _).2
    hc (W.whole_formula A D₀ ha hk hn U J hg (same _)) hg (W.v_down A hn J.path h₁) ?_
  by_cases hr : h.groupCharge g*(f.spot C j 0).x ≲ₐ P.G (f.spot C j 0)
  · have ho := hh.toBasic.cap hp (A.slot_order x) ⟨((W.charge J.left.cell).1.mul_right _).trans hr,
      hg.trans ((W.charge J.left.cell).2.mul_right _)⟩
    exact (W.entry_torque A ha hn U J hg (same _)).trans
      (Slack.of_le (mul_le_mul_of_nonneg_right ho ht.le) _)
  have hu : 0 ≤ scalar tiny P.rateCap := scalar_le.mpr P.cap_nn
  exact (Slack.le_zero (Spot.torque_small (smaller hr) _)).trans
    (Slack.of_le (mul_nonneg hu ht.le) _)

end Clear
end Node
end Hierarchy.Family

end STLC3
