/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SortCommon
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

namespace Comparison
variable (W : h.Comparison P g l r L Δ x j j' z) (A : f.Scene b α μ R k)
include W

include A

lemma large_pressure (hg : (P.G (f.spot C x 1)) ≲ₐ (amountAt f C x)) : priceOrder (h.groupCharge g) ≤ L*(f.spot C x 1).ordX :=
  W.pressure A W.left (right_mem_Icc.mpr zero_le_one)
    ((W.initial A).profile_order W.nonzero) (W.data.common _)
    (W.exit_minor A W.left W.start W.complete.before W.complete.first hg (same _)) hg

lemma small_pressure (hh : (P.G (f.spot C z 0)) ≲ₐ (entryAt f C z)) : priceOrder (h.groupCharge g) ≤ L*(f.spot C z 0).ordX :=
  W.pressure A W.right (left_mem_Icc.mpr zero_le_one)
    ((W.final A).profile_order W.nonzero) (W.data.common _)
    (W.entry_minor A W.stop W.right W.complete.after W.complete.last hh (same _)) hh

lemma drop_fee (hm : priceOrder (h.groupCharge g) ≤ L*(f.spot C x 1).ordX ∨
      priceOrder (h.groupCharge g) ≤ L*(f.spot C z 0).ordX)
    (hf : V.height (i z) < V.height (i x)) : (entryAt f C z) ≪ₐ (amountAt f C x) :=
  W.height_drop A W.mesh W.left W.right W.ordered (right_mem_Icc.mpr zero_le_one)
    (left_mem_Icc.mpr zero_le_one) (W.passage_level A).lower hm (W.data.height _) hf

lemma fees_differ (hg : (P.G (f.spot C x 1)) ≲ₐ (amountAt f C x)) (he : (amountAt f C x) ∼ₐ (entryAt f C z)) : False := by
  have hh := (W.initial A).height_drop (W.final A) W.room (f.slot_spread W.ordered)
    W.decreasing (W.passage_level A) he
  exact (W.drop_fee A (.inl (W.large_pressure A hg)) hh).not_ge (W.d_pos A).ne' he.upper

lemma fees : (amountAt f C x)+(entryAt f C z) ≲ₐ (P.G (f.spot C x 1))+(P.G (f.spot C z 0)) := by
  have hd := W.d_pos A
  have he := W.e_pos A
  have hg := Scale.first W.gl_pos.le W.gs_pos.le
  have hh := Scale.last W.gl_pos.le W.gs_pos.le
  by_contra hn
  have hm := smaller hn
  have h₁ := Scale.first hd.le he.le
  have h₂ := Scale.last hd.le he.le
  have hu := W.fee_error A (hg.trans hm.weak) (hh.trans hm.weak) h₁ h₂
    (hg.faint hm) (hh.faint hm)
  have hv : (amountAt f C x)+(entryAt f C z) ≲ₐ (entryAt f C z) := by
    by_contra h
    have hr := smaller h
    exact unit_of_ne (add_pos hd he).ne'
      ((show (amountAt f C x) ≪ₐ (amountAt f C x)+(entryAt f C z) by simpa using hu.add hr).add hr)
  have hde : (amountAt f C x) ∼ₐ (entryAt f C z) := hu.trans hv
  exact W.fees_differ A (hg.trans (hm.weak.trans (hv.trans hde.lower))) hde

lemma d_bound : (amountAt f C x) ≲ₐ (P.G (f.spot C x 1))+(P.G (f.spot C z 0)) := (Scale.first (W.d_pos A).le (W.e_pos A).le).trans (W.fees A)
lemma e_bound : (entryAt f C z) ≲ₐ (P.G (f.spot C x 1))+(P.G (f.spot C z 0)) := (Scale.last (W.d_pos A).le (W.e_pos A).le).trans (W.fees A)

end Comparison
end Node
end Hierarchy.Family

end STLC3
