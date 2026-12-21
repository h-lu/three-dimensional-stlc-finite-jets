/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ZeroTest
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
variable (hz : P.key = 0)
include hz

lemma zero_outward (hs : l+3 ≤ r) : False := by
  obtain ⟨x,hx,_,hs⟩ := W.selected W.zone.valid.carrier hs
  obtain ⟨j,j',hj,hj',J,he,hh⟩ := hx.stop
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have w := W.turn_in A hj.cell hj'.cell hj.mem hj'.mem he hh
  have hm := (W.zero_mass A D₀ ha hk hn hz hj h₁).trans (W.radius_cost hj' _).2
  have hu := W.zero_thread A D₀ ha hk hn hz hx hj J
  have hp := hu.pay (w.zero_price hz hm) (W.radius_cost hj' _).2
  have hv := W.charged A hx.cell hx.mem h₀
  exact hv.no_later hj'.mem hk (f.slot_spread (J.order.trans_lt he))
    ((W.charge hx.cell).1.trans (W.charge hj'.cell).2)
    ((W.zero_mass A D₀ ha hk hn hz hx h₀).trans (W.radius_cost hj' _).2)
    (FastSector.Pattern.zero_cost hz _ _) hp
    (hs.test A C (W.zone.members _ hj'.mem) (hv.toReport.distinct hj'.mem hx.mem))
end Clear
end Node
end Hierarchy.Family

end STLC3
