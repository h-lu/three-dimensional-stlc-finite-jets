/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RiseRight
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

lemma strong (hb : 1 < P.b) (U : h.Reads g J) :
    0 < J.a ∧ 0 < J.amount (f.spot C x 1) ∧ J.amount (f.spot C x 1) ≍ₐ (amountAt f C x) := by
  obtain ⟨L₀,U'⟩ := W.term (i z)
  have hd := W.d_pos A
  have hs := W.left_bound A U
  have hv := W.sort_height A U U' hs (W.fee_scale A).1 (W.fee_falls A).weak
  have hn := ((W.small U').powers (W.final A).toReport W.right.mem W.rises.ne').2
  have hp : 0 < (L₀.key.2:ℝ) := Nat.cast_pos.mpr (by unfold Individual.b at hn; omega)
  obtain ⟨hl,hm⟩ := W.positive_end A U'
  have ht := mul_pos (scalar_pos.mpr hp) hl
  have hh := ((W.left_matches A).1.trans hm.2).trans (scalar_factor hp.ne' _).2
  have hu : (amountAt f C x) ≲ₐ J.amount (f.spot C x 1) := by
    by_contra h
    exact (hv.small ht.le (Faint.unit_mul (scalar_size _ _) (smaller h)) (same _)).not_ge hd.ne' hh
  obtain ⟨e,he,h₀⟩ := hv
  have hx := (le_abs_self e).trans_lt ((he.trans hh).lt ht)
  have hj : 0 < scalar tiny (J.key.2:ℝ)*J.amount (f.spot C x 1) := by linarith only [hx,h₀]
  exact ⟨W.positive_power A U hs hu hd.ne',
    pos_of_mul_pos_right hj (scalar_le.mpr (Nat.cast_nonneg _)),hs.height,hu⟩

theorem rise : h.Rise P g l r x j j' z := by
  refine ⟨W.toPassage,W.nonzero,W.positive,W.degree,W.drop,W.left_matches A,
    (W.fee_scale A).1,?_⟩
  intro hb
  obtain ⟨J,U⟩ := W.term (i x)
  exact ⟨J,U,W.strong A hb U⟩

end Increase
end Node
end Hierarchy.Family

end STLC3
