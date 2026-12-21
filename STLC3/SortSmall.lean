/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SortCosts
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

lemma left_sign (hd : (amountAt f C x) ≪ₐ (P.G (f.spot C x 1))) : (P.a:ℝ)*(P.B (i x)) ≤ 0 := by
  have ht := W.left_cost A W.left W.start W.complete.before W.complete.first (same _) hd.weak
  exact (ht.trans (Slack.le_zero ((Spot.slope_size (W.initial A).toBasic
    (A.order_pos _) _ _).1.faint hd))).scalar_sign W.gl_pos

lemma right_sign (he : (entryAt f C z) ≪ₐ (P.G (f.spot C z 0))) : 0 ≤ (P.a:ℝ)*(P.B (i z)) := by
  have ht := W.right_cost A W.stop W.right W.complete.after W.complete.last (same _) he.weak
  exact neg_nonpos.mp ((ht.trans (Slack.le_zero ((Spot.slope_size (W.final A).toBasic
    (A.order_pos _) _ _).1.faint he))).scalar_sign W.gs_pos)

lemma d_linear (hb : P.b = 1) (hd : (amountAt f C x) ≲ₐ (P.G (f.spot C x 1))) : (amountAt f C x) ≪ₐ (P.G (f.spot C x 1)) :=
  W.linear_fee A W.table W.left (right_mem_Icc.mpr zero_le_one) hb hd

lemma e_linear (hb : P.b = 1) (he : (entryAt f C z) ≲ₐ (P.G (f.spot C z 0))) : (entryAt f C z) ≪ₐ (P.G (f.spot C z 0)) :=
  W.linear_fee A W.table W.right (left_mem_Icc.mpr zero_le_one) hb he

lemma linear_sign (hb : P.b = 1) (ha : P.a < 0) : (P.B (i z)) ≤ 0 := by
  have hg := P.falling (W.initial A).toBasic (W.final A).toBasic ha.le W.decreasing.weak
    (W.passage_level A).upper
  have he := (W.e_bound A).trans (hg.add (same _))
  have ht := W.right_sign A (W.e_linear A hb he)
  exact nonpos_of_mul_nonneg_right ht (by exact_mod_cast ha)

end Comparison
end Node
end Hierarchy.Family

end STLC3
