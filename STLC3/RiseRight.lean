/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RiseLeft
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

lemma fee_scale : f.slotCharge x*(f.spot C x 1).x ≪ₐ (amountAt f C x) ∧ (P.G (f.spot C z 0)) ≲ₐ (amountAt f C x) ∧ (entryAt f C z) ≲ₐ (amountAt f C x) := by
  obtain ⟨J,U⟩ := W.term (i x)
  have hs := W.left_bound A U
  exact ⟨W.prior_cost A U hs,W.end_bound A U hs⟩

lemma fee_falls : (entryAt f C z) ≪ₐ (amountAt f C x) := by
  obtain ⟨ht,hg,he⟩ := W.fee_scale A
  apply smaller
  intro hd
  have hh := W.small_pressure A (hg.trans hd)
  have hv := (W.charge W.right.cell).1.trans (W.charge W.left.cell).2
  have hf := (W.final A).tall (((hv.mul W.drop.weak).faint ht).trans hd)
  rcases lt_or_ge (V.height (i z)) (V.height (i x)) with hl|hl
  · exact (W.drop_fee A (.inr hh) hl).not_ge (W.d_pos A).ne' hd
  have hu := W.sharp_growth A W.left W.right W.ordered (right_mem_Icc.mpr zero_le_one)
    (left_mem_Icc.mpr zero_le_one) W.drop hf hl
  exact hu.not_ge (W.e_pos A).ne' he

lemma left_matches : (amountAt f C x) ≍ₐ (P.G (f.spot C z 0)) := by
  obtain ⟨J,U⟩ := W.term (i x)
  obtain ⟨L₀,U'⟩ := W.term (i z)
  have hs := W.left_bound A U
  have hd := W.d_pos A
  refine ⟨?_,(W.fee_scale A).2.1⟩
  by_contra hn
  have hh := (W.positive_end A U').2.1.faint (smaller hn)
  obtain ⟨ht,hu⟩ := W.cancel_left A U U' hs (W.fee_scale A).1 (W.fee_falls A) hh
  have hj : J.amount (f.spot C x 1) ≍ₐ (amountAt f C x) := by
    have he : J.amount (f.spot C x 1) ∼ₐ -(amountAt f C x) := by
      rw [Equivalent,sub_neg_eq_add,Faint.neg_right]
      exact ht
    simpa only [Equiscale,Dominated.neg_right,Dominated.neg_left] using he.size
  have hb : 0 < (J.key.2:ℝ) := by
    have hv := W.individual_linear W.left (right_mem_Icc.mpr zero_le_one) A (J := J)
    by_contra! he
    exact hv (by rw [Individual.b,show J.key.2 = 0 from Nat.eq_zero_of_le_zero (by exact_mod_cast he)]) hj
  have hf := Faint.unit_mul (scalar_size tiny (J.key.2:ℝ)) ht
  rw [mul_add] at hf
  obtain ⟨e,he,h₀⟩ := hu
  have hl : Slack (scalar tiny (J.key.2:ℝ)*(amountAt f C x)) 0 (amountAt f C x) :=
    ⟨_,hf.add he,by linarith only [h₀]⟩
  exact hb.not_ge (hl.scalar_sign hd)

end Increase
end Node
end Hierarchy.Family

end STLC3
