/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SortGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
variable {𝕂 : Type} [_root_.Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
    {x y z u v a b c d : 𝕂}


lemma charge_ceiling (hu : a ≤ u) (hv : -b ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : a*x+z-(b*y+d) ≪ₐ x+y) :
    d ≤ (u+1)*x+(v+1)*y+z := by
  have hh := h.le
  rw [abs_of_nonneg (add_nonneg hx hy)] at hh
  linarith only [neg_le_abs (a*x+z-(b*y+d)),hh,mul_le_mul_of_nonneg_right hu hx,
    mul_le_mul_of_nonneg_right hv hy]

lemma charge_gap {w : 𝕂} (hx : 0 < x) (hy : 0 ≤ y) (hd : 0 < d)
    (ha : 0 < a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hs : 2*(u+v+a) < w*a) (hz : a*x ≤ z)
    (h : d ≤ u*x+v*y+z) (h₁ : Under (w*z) d)
    (h₂ : Under (w*z*y) (d*x)) : False := by
  have hb : w*a*x ≤ 2*d := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hz hw).trans h₁.twice
  have hc : w*a*y ≤ 2*d := by
    apply le_of_mul_le_mul_right _ hx
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hw) hy
    linarith only [hh,h₂.twice]
  have he := mul_le_mul_of_nonneg_left h (mul_nonneg hw ha.le)
  linarith only [he,mul_le_mul_of_nonneg_left hb hu,mul_le_mul_of_nonneg_left hc hv,
    mul_le_mul_of_nonneg_left h₁.twice ha.le,mul_lt_mul_of_pos_right hs hd]

end Scale
namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}


def Pattern.minimum (P : Pattern C) (L : ℕ) (i : Label m) :=
  threshold L |(P.a:ℝ)*P.B i|/2

def Pattern.factor (P : Pattern C) (L : ℕ) (i j : Label m) :=
  2*((|P.B i|+1)+(|P.B j|+1)+P.minimum L i)/(P.minimum L i)+1

def Pattern.Spread (P : Pattern C) (K : ℝ) (L : ℕ) :=
  ∀ i j, C.Room K (P.factor L i j)

lemma Fan.spread (H : Fan F X) (L : ℕ) :
    ∀ᶠ K in atTop, ∀ (V : View H) (C : Lens V) (P : Pattern C), P.Spread K L :=
  eventually_all.mpr fun _ => eventually_all.mpr fun C => eventually_all.mpr fun P =>
    eventually_all.mpr fun i => eventually_all.mpr fun j => C.room (P.factor L i j)

lemma Pattern.minimum_pos (P : Pattern C) (L : ℕ) (ha : (P.a:ℝ)*P.B i ≠ 0) :
    0 < P.minimum L i := half_pos (threshold_pos _ (abs_pos.mpr ha))

lemma Pattern.factor_gap (P : Pattern C) (L : ℕ) (j : Label m) (ha : (P.a:ℝ)*P.B i ≠ 0) :
    0 ≤ P.factor L i j ∧
    2*((|P.B i|+1)+(|P.B j|+1)+P.minimum L i) < P.factor L i j*P.minimum L i := by
  have ht := P.minimum_pos L ha
  rw [factor,add_mul,div_mul_cancel₀ _ ht.ne',one_mul]
  constructor
  · positivity
  exact lt_add_of_pos_right _ ht

end FastSector

end STLC3
