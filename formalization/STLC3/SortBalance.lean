/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SortSmall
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


lemma gl_sum : (P.G (f.spot C x 1)) ≲ₐ (P.G (f.spot C x 1))+(P.G (f.spot C z 0)) := Scale.first W.gl_pos.le W.gs_pos.le
lemma gs_sum : (P.G (f.spot C z 0)) ≲ₐ (P.G (f.spot C x 1))+(P.G (f.spot C z 0)) := Scale.last W.gl_pos.le W.gs_pos.le

include A

lemma balance : (scalar tiny (P.B (i x)))*(P.G (f.spot C x 1))+(amountAt f C x) - ((scalar tiny (P.B (i z)))*(P.G (f.spot C z 0))+(entryAt f C z)) ≪ₐ (P.G (f.spot C x 1))+(P.G (f.spot C z 0)) :=
  W.common A W.gl_sum W.gs_sum (W.d_bound A) (W.e_bound A)

lemma increasing_g (ha : 0 ≤ P.a) : (P.G (f.spot C z 0)) ≲ₐ (P.G (f.spot C x 1)) :=
  P.rising (W.final A).toBasic (W.initial A).toBasic ha W.decreasing.weak
    (W.passage_level A).lower

lemma decreasing_g (ha : P.a ≤ 0) : (P.G (f.spot C x 1)) ≲ₐ (P.G (f.spot C z 0)) :=
  P.falling (W.initial A).toBasic (W.final A).toBasic ha W.decreasing.weak
    (W.passage_level A).upper

lemma profile_sort : Slack ((scalar tiny (P.B (i z)))*(P.G (f.spot C z 0))) ((scalar tiny (P.B (i x)))*(P.G (f.spot C x 1))) ((P.G (f.spot C x 1))+(P.G (f.spot C z 0))) := by
  rcases (show 1 ≤ P.b from W.degree).eq_or_lt with hb|hb
  · by_cases hd : (amountAt f C x) ≲ₐ (P.G (f.spot C x 1))
    · have hs := (W.d_linear A hb.symm hd).trans W.gl_sum
      have hh := (Slack.of_error (W.balance A).reverse).drop (W.e_pos A).le
      exact hh.trans (by exact ⟨_,hs,le_rfl⟩)
    have ha : P.a < 0 := by
      by_contra! hn
      exact hd ((W.d_bound A).trans ((same _).add (W.increasing_g A hn)))
    have hk : (scalar tiny (P.B (i z))) ≤ 0 := scalar_le.mpr (W.linear_sign A hb.symm ha)
    have hs := (smaller hd).trans (W.d_bound A)
    exact (Slack.of_le (mul_nonpos_of_nonpos_of_nonneg hk W.gs_pos.le) _).trans
      (Slack.ge_zero (Faint.unit_mul (scalar_size _ _) hs))
  exact W.curved A hb W.gl_sum W.gs_sum (W.d_bound A) (W.e_bound A)

lemma fee_sort : Slack (amountAt f C x) (entryAt f C z) ((P.G (f.spot C x 1))+(P.G (f.spot C z 0))) := by
  obtain ⟨u,hu,hv⟩ := W.profile_sort A
  exact ⟨_,(W.balance A).add hu,by linarith only [hv]⟩

end Comparison
end Node
end Hierarchy.Family

end STLC3
