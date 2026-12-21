/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RadialScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

variable {d : Label m × Bool} {P₀ : Pattern C} {a b c : Value tiny}

variable {E : Spot}

namespace HPath
variable (J : S.HPath D P₀ T)
include J


lemma carry (hs : S.RadialScale P₀ T R) (hd : D.RadialScale P₀ T R)
    (hq : D.Q C ≲ₐ R) : D.Q C - S.Q C ≪ₐ R := by
  have hu := J.travel (|S.Q C| + |R|) (hs.extend (right_abs _ _))
    (hd.extend (right_abs _ _)) (left_abs _ _)
  exact (hu.trans (abs_sum (hu.shift hq (same _)) (same _))).reverse

lemma reprice (he : T ≲ₐ M) : S.HPath D P₀ M :=
  ⟨J.first,J.last,J.rising,J.falling,J.level,
    fun R hs hd => J.travel R (hs.price he) (hd.price he)⟩

lemma trans (W : D.HPath E P₀ T) : S.HPath E P₀ T := by
  refine ⟨J.first,W.last,fun h => (J.rising h).trans (W.rising h),
    fun h => (W.falling h).trans (J.falling h),J.level.trans W.level,?_⟩
  intro R hs hd hq
  have hh : D.RadialScale P₀ T R := by
    apply hs.between hd J.first.toBasic W.last.toBasic J.last.toBasic J.level.lower W.level.upper
    rcases C.ε_ne.lt_or_gt with h|h
    · exact .inr ⟨(J.falling h).weak,(W.falling h).weak⟩
    exact .inl ⟨(J.rising h).weak,(W.rising h).weak⟩
  have he := J.travel R hs hh hq
  exact he.step (W.travel R hh hd (add_diff he.reverse.weak hq))

lemma profile_start (ha : 0 ≤ C.ε * (P₀.a : ℝ)) : P₀.G S ≲ₐ P₀.G D := by
  rcases C.ε_ne.lt_or_gt with hn|hn
  · have ht : (P₀.a:ℝ) ≤ 0 := le_of_not_gt fun h => ha.not_gt (mul_neg_of_neg_of_pos hn h)
    exact P₀.falling J.first.toBasic J.last.toBasic (by exact_mod_cast ht) (J.falling hn).weak J.level.upper
  have ht := nonneg_of_mul_nonneg_right ha hn
  exact P₀.rising J.first.toBasic J.last.toBasic (by exact_mod_cast ht) (J.rising hn).weak J.level.upper

lemma profile_end (ha : C.ε * (P₀.a : ℝ) ≤ 0) : P₀.G D ≲ₐ P₀.G S := by
  rcases C.ε_ne.lt_or_gt with hn|hn
  · have ht : 0 ≤ (P₀.a:ℝ) := le_of_not_gt fun h => ha.not_gt (mul_pos_of_neg_of_neg hn h)
    exact P₀.rising J.last.toBasic J.first.toBasic (by exact_mod_cast ht) (J.falling hn).weak J.level.lower
  have ht := nonpos_of_mul_nonpos_right ha hn
  exact P₀.falling J.last.toBasic J.first.toBasic (by exact_mod_cast ht) (J.rising hn).weak J.level.lower

end HPath
end Spot
end FastSector

end STLC3
