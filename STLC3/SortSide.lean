/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SideDegree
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

lemma side_degree (ha : P.a < 0) (hc : (P.B (i x)) ≠ 0)
    (hl : V.height (i z) > 0 → priceOrder (h.groupCharge g) ≤ L*(f.spot C x 1).ordX)
    (hb : L₀.a < 0)
    (hs : (P.a:ℝ)*(f.spot C x 1).ordX+P.b*(f.spot C x 1).ordY < L₀.degree (f.spot C x 1)) :
    (P.a:ℝ)*(f.spot C x 1).ordX+P.b*(f.spot C x 1).ordY < L₀.degree (f.spot C z 0) := by
  have h₁ := W.initial A
  have h₂ := W.final A
  have hx := h₁.xr.1
  have hz := h₂.xr.1
  have hy := h₁.yr.1
  have ht := Spot.ordY_eq (W.passage_level A).size
  have hp : (P.a:ℝ) < 0 := Int.cast_lt_zero.mpr ha
  have hq : (L₀.a:ℝ) < 0 := Int.cast_lt_zero.mpr hb
  have hn : -(V.height (i z):ℝ) ≤ L₀.a := by
    have hg := L₀.a_lower
    exact_mod_cast (show -(V.height (i z):ℤ) ≤ L₀.a by omega)
  rw [Individual.degree] at hs ⊢
  rw [← ht]
  rcases lt_trichotomy L₀.b P.b with h|h|h
  · have hm : -(V.height (i x):ℝ) ≤ P.a := by
      have hg := (P.B_order hc).2
      exact_mod_cast (show -(V.height (i x):ℤ) ≤ P.a by omega)
    have hj : (L₀.b:ℝ)+1 ≤ P.b := by exact_mod_cast h
    linarith only [hs,mul_le_mul_of_nonneg_right hm hx.le,mul_le_mul_of_nonneg_right hj hy.le,
      h₁.y_degree W.left.mem,mul_neg_of_neg_of_pos hq hx]
  · rw [h] at hs ⊢
    have he : P.a < L₀.a := Int.cast_lt.mp (lt_of_mul_lt_mul_right
      (lt_of_add_lt_add_right hs) hx.le)
    have hi : 0 < V.height (i z) := by
      have := L₀.a_lower
      omega
    have hg := W.grid_compare A W.mesh W.left W.right W.ordered (right_mem_Icc.mpr zero_le_one)
      (left_mem_Icc.mpr zero_le_one) hi (.inl (hl hi)) W.data.power
      (e := L₀.a.natAbs) (by omega)
    rw [show (L₀.a.natAbs:ℝ) = -(L₀.a:ℝ) by
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_neg hb,Int.cast_neg],
      show (P.a.natAbs:ℝ) = -(P.a:ℝ) by
        rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_neg ha,Int.cast_neg]] at hg
    linarith only [hg]
  have hj : (P.b:ℝ)+1 ≤ L₀.b := by exact_mod_cast h
  have hv := h₂.y_degree W.right.mem
  rw [← ht] at hv
  linarith only [mul_le_mul_of_nonneg_right hn hz.le,mul_le_mul_of_nonneg_right hj hy.le,
    hv,mul_neg_of_neg_of_pos hp hx]

end Comparison
end Node
end Hierarchy.Family

end STLC3
