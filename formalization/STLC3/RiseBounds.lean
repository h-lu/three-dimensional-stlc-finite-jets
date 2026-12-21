/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RiseInputs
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


variable {x z j₀ j₁ : Fin n} {M T N₀ : Value tiny} {σ : ℝ}

variable {d₀ : FastLabel F X} {P' : FastSector.Pattern (C.pivot d₀)}
    {Δ : Finset ℝ} {L₀ : Individual C (i z)} {J : Individual C (i x)}

namespace Increase
variable (W : h.Increase P g l r L Δ x j j' z) (A : f.Scene b α μ R k)
include W

include A

lemma end_bound (U : h.Reads g J) (hs : J.Size (f.spot C x 1) (f.slotCharge x) M) :
    (P.G (f.spot C z 0)) ≲ₐ M ∧ (entryAt f C z) ≲ₐ M := by
  obtain ⟨L₀,U'⟩ := W.term (i z)
  have ht := W.prior_cost A U hs
  obtain ⟨hp,hv⟩ := W.positive_end A U'
  have he : (entryAt f C z) ≲ₐ M := by
    by_contra hn
    have hh := smaller hn
    have hc := W.connection A U U' (hs.trans hh.weak) (ht.trans hh.weak) (same _)
    have hd : J.amount (f.spot C x 1)+(amountAt f C x) ≪ₐ (entryAt f C z) := (hs.height.faint hh).add (hs.fee.faint hh)
    change J.amount (f.spot C x 1)+(amountAt f C x)-(L₀.amount (f.spot C z 0)+(entryAt f C z)) ≪ₐ (entryAt f C z) at hc
    have hb : L₀.amount (f.spot C z 0)+(entryAt f C z) ≪ₐ (entryAt f C z) := by simpa only [sub_sub_cancel] using hd.sub hc
    exact hb.not_ge (W.e_pos A).ne' (Scale.last hp.le (W.e_pos A).le)
  exact ⟨hv.2.trans (W.arrival_amount A U U' hs ht he),he⟩

lemma positive_power (U : h.Reads g J) (hs : J.Size (f.spot C x 1) (f.slotCharge x) M)
    (hn : M ≲ₐ J.amount (f.spot C x 1)) (hm : M ≠ 0) : 0 < J.a := by
  have he := J.smaller (U.point W.bound W.right.cell (left_mem_Icc.mpr zero_le_one))
    (W.final A).toReport W.left.mem W.vanishes
  by_contra! ha
  have hh := J.same_level (W.initial A).toBasic (W.final A).toBasic
    W.decreasing.weak (W.passage_level A) ha
  exact unit_of_ne hm (((hn.trans hh).faint he).trans (W.end_bound A U hs).1)

end Increase
end Node
end Hierarchy.Family

end STLC3
