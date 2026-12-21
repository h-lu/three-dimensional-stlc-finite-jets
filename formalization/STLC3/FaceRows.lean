/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FaceWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector.PlaneWeight
open Taylor Polynomial
variable {w : PlaneWeight} {δ L k l : ℕ} {f : ℝ × ℝ → ℝ} {p q : ℝ[X]} {a b : ℝ}

structure First (w : PlaneWeight) (δ L : ℕ) (g : ℝ → ℝ) (p : ℝ[X]) : Prop where
  read : ∀ l, w.level δ 0 l = L → p.coeff l = term g l
  used : ∀ l, p.coeff l ≠ 0 → w.level δ 0 l = L

lemma First.zero {g : ℝ → ℝ} (h : ∀ l, w.level δ 0 l = L → term g l = 0) :
    w.First δ L g 0 := ⟨fun l hl => (coeff_zero _).trans (h l hl).symm,by simp⟩

lemma First.mono {g : ℝ → ℝ} (h : w.level δ 0 l = L) :
    w.First δ L g (monomial l (term g l)) := by
  constructor
  · intro n hn
    rw [level_fst (hn.trans h.symm),coeff_monomial,Finsupp.single_eq_same]
  intro n hn
  by_cases he : n = l
  · rwa [he]
  exact (hn (by rw [coeff_monomial,Finsupp.single_eq_of_ne he])).elim

lemma First.add (h : w.First δ L (row f 0) p)
    (hq : w.Face (δ+w.x) L (tail f) q) : w.Face δ L f (p+q) := by
  constructor
  · intro k l hl
    rw [coeff_add]
    cases k with
    | zero =>
      have hz : q.coeff l = 0 := by
        by_contra hb
        obtain ⟨k,hk⟩ := hq.used _ hb
        rw [level_next] at hk
        exact Nat.succ_ne_zero k (level_inj (hk.trans hl.symm))
      exact (congrArg (· + q.coeff l) (h.read l hl)).trans (by rw [hz,add_zero]; rfl)
    | succ k =>
      have hz : p.coeff l = 0 := by
        by_contra hb
        exact Nat.succ_ne_zero k (level_inj (hl.trans (h.used _ hb).symm))
      rw [hz,zero_add,cell_succ,hq.read _ _ ((level_next ..).trans hl)]
  intro l hl
  rw [coeff_add] at hl
  by_cases hb : p.coeff l = 0
  · rw [hb,zero_add] at hl
    obtain ⟨k,hk⟩ := hq.used _ hl
    exact ⟨k+1,(level_next ..).symm.trans hk⟩
  exact ⟨0,h.used _ hb⟩

def limitValue (w : PlaneWeight) (δ L : ℕ) (p : ℝ[X]) (a b : ℝ) :=
  a ^ (w.ratio L - w.ratio δ) * p.eval (b / a ^ w.ratio w.y)

lemma limit_add (w : PlaneWeight) (δ L : ℕ) (p q : ℝ[X]) (ha : 0 < a) (b : ℝ) :
    w.limitValue δ L (p+q) a b =
      w.limitValue δ L p a b + a*w.limitValue (δ+w.x) L q a b := by
  unfold limitValue
  rw [eval_add,mul_add,← mul_assoc,mul_comm a,← Real.rpow_add_one ha.ne',ratio_add,ratio_x,
    show w.ratio L - (w.ratio δ + 1) + 1 = w.ratio L - w.ratio δ by ring]

lemma limit_mono (h : w.level δ 0 l = L) (ha : 0 < a) (b c : ℝ) :
    w.limitValue δ L (monomial l c) a b = b^l*c := by
  unfold limitValue
  rw [ratio_level h,Nat.cast_zero,add_zero,add_comm (w.ratio δ),add_sub_cancel_right,
    Real.rpow_mul_natCast ha.le,eval_monomial,div_pow]
  have ht := Real.rpow_pos_of_pos ha (w.ratio w.y)
  field_simp

end FastSector.PlaneWeight

end STLC3
