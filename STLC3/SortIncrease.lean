/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SortSign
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

lemma gl_under (ha : P.a ≤ 0) : Under (P.G (f.spot C x 1)) (P.G (f.spot C z 0)) :=
  (W.initial A).g_right (W.final A).toBasic W.nonzero W.decreasing (W.passage_level A) ha

lemma gs_under (ha : 0 ≤ P.a) : Under (P.G (f.spot C z 0)) (P.G (f.spot C x 1)) :=
  (W.initial A).g_left (W.final A).toBasic W.nonzero W.decreasing (W.passage_level A) ha

lemma larger_index (hk : P.Spread K L) (hi : (P.B (i x)) < (P.B (i z))) : 0 < P.a := by
  by_contra! ha
  have hs := W.gl_under A ha
  have ho := W.profile_sort A
  by_cases hc : 0 ≤ P.B (i x)
  · exact hi.not_ge (ho.coeff_pos W.gs_pos hc hs)
  have hn' := lt_of_not_ge hc
  have hh : 0 ≤ P.a := by
    by_contra! hn
    exact (W.sign A hk).not_gt (mul_pos_of_neg_of_neg (Int.cast_lt_zero.mpr hn)
      hn')
  exact hi.not_ge (ho.coeff_neg W.gs_pos hn'.le (W.gs_under A hh) hs.weak)

theorem increase (hk : P.Spread K L) (hi : (P.B (i x)) < (P.B (i z))) :
    0 < P.a ∧ (P.B (i x)) = 0 ∧ 0 < (P.B (i z)) ∧ (f.spot C z 0).x ≪ₐ (f.spot C x 1).x := by
  have ha := W.larger_index A hk hi
  have hs := W.gs_under A ha.le
  have hc : (P.B (i x)) ≤ 0 := nonpos_of_mul_nonpos_right (W.sign A hk) (by exact_mod_cast ha)
  have hg : (P.G (f.spot C z 0)) ≪ₐ (P.G (f.spot C x 1)) := smaller fun he =>
    hi.not_ge ((W.profile_sort A).coeff_neg W.gs_pos hc hs he)
  have hf := (W.profile_sort A).scale ((same _).add hs.weak)
  have hb := ((Slack.ge_zero (Faint.unit_mul (scalar_size _ _) hg)).trans hf).sign_scalar W.gl_pos
  refine ⟨ha,le_antisymm hc hb,hb.trans_lt hi,smaller fun hx => ?_⟩
  exact hg.not_ge W.gl_pos.ne' (P.rising (W.initial A).toBasic (W.final A).toBasic
    ha.le hx (W.passage_level A).upper)

end Comparison
end Node
end Hierarchy.Family

end STLC3
