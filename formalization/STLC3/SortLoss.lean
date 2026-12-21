/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SortSeparation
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

lemma price_loss (hk : P.Spread K L) (ha : (P.a:ℝ)*(P.B (i x)) ≠ 0)
    (hd : scalar tiny (P.minimum L (i x))*(P.G (f.spot C x 1)) ≤ (amountAt f C x)) :
    V.height (i z) < V.height (i x) := by
  by_contra! hh
  have hm := P.minimum_pos L ha
  have ht := P.factor_gap L (i z) ha
  have hu := W.passage_level A
  have hv := f.slot_spread W.ordered
  have h₁ := (W.initial A).later_growth (W.final A) (hk (i x) (i z)) ht.1 hv
    W.decreasing (.of_equiv (W.initial A).yp.le hu) hh
  have h₂ := (W.initial A).weighted_growth (W.final A) (hk (i x) (i z)) ht.1 hv
    W.decreasing hu hh W.nonzero (mul_ne_zero_iff.mp ha).2
  have hb := charge_ceiling (scalar_le.mpr (le_abs_self (P.B (i x))))
    (u := scalar tiny |(P.B (i x))|) (v := scalar tiny |(P.B (i z))|)
    (show -(scalar tiny (P.B (i z))) ≤ scalar tiny |(P.B (i z))| from scalar_le.mpr (neg_le_abs _))
    W.gl_pos.le W.gs_pos.le (W.balance A)
  have hw : 2*((scalar tiny |(P.B (i x))|+1)+(scalar tiny |(P.B (i z))|+1)+scalar tiny (P.minimum L (i x))) <
      scalar tiny (P.factor L (i x) (i z))*scalar tiny (P.minimum L (i x)) :=
    along_lt.mpr (Eventually.of_forall fun _ => ht.2)
  exact charge_gap W.gl_pos W.gs_pos.le (W.e_pos A) (scalar_pos.mpr hm)
    (add_nonneg (scalar_le.mpr (abs_nonneg _)) zero_le_one)
    (add_nonneg (scalar_le.mpr (abs_nonneg _)) zero_le_one)
    (scalar_le.mpr ht.1) hw hd hb h₁ h₂

lemma price_drop (hk : P.Spread K L) (ha : (P.a:ℝ)*(P.B (i x)) ≠ 0)
    (hd : scalar tiny (P.minimum L (i x))*(P.G (f.spot C x 1)) ≤ (amountAt f C x)) : (entryAt f C z) ≪ₐ (amountAt f C x) := by
  have hm := (scalar_pos (U := tiny)).mpr (P.minimum_pos L ha)
  have hg := (scalar_factor (P.minimum_pos L ha).ne' _).2.trans
    (below (mul_pos hm W.gl_pos).le hd)
  exact W.drop_fee A (.inl (W.large_pressure A hg)) (W.price_loss A hk ha hd)

end Comparison
end Node
end Hierarchy.Family

end STLC3
