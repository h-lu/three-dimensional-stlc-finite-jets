/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MonomialSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame.Preparation Taylor
variable {e a b c : ℕ × ℕ} {s t : Set (ℕ × ℕ)} {x y u v : Value tiny}
    {w : PlaneWeight} {k l n : ℕ} {f g : ℝ × ℝ → ℝ} {Ξ : Finset Power}

namespace Monom
open PlaneWeight
variable {p : ℝ × ℝ} {A B c₀ d : ℝ} {G : Block → ℝ}


def wt (w : PlaneWeight) (a : ℕ × ℕ) := w.level 0 a.1 a.2

lemma val_wt (w : PlaneWeight) (a : ℕ × ℕ) : val a w.R w.S = grain^(wt w a) := by
  simp only [val,R,S,wt,level,zero_add,pow_add,pow_mul]

lemma First.strict (h : First s a w.R w.S) (hb : b ∈ s) (hne : b ≠ a) :
    wt w a < wt w b := by
  have he := h.2 b hb hne
  rw [val_wt,val_wt] at he
  exact lt_of_not_ge fun ha => he.not_ge (pow_ne_zero _ grain_pos.ne') (grain_below ha)

lemma First.allows (h : First (support f) a w.R w.S) : w.Allows 0 (wt w a) f := by
  intro i j hij
  by_cases he : (i,j) = a
  · exact (congrArg (wt w) he).ge
  exact (h.strict (b := (i,j)) hij he).le

open Polynomial in
lemma face (h : First (support f) a w.R w.S)
    {P : ℝ[X]} (hh : w.Face 0 (wt w a) f P) :
    P = monomial a.2 (Taylor.cell f a.1 a.2) := by
  ext j
  rw [coeff_monomial,Finsupp.single_apply]
  split
  next he => subst j; exact hh.read _ _ rfl
  next he =>
    by_contra hn
    obtain ⟨i,hi⟩ := hh.used j hn
    rw [hh.read _ _ hi] at hn
    exact (h.strict (b := (i,j)) hn (fun hj => he (congrArg Prod.snd hj.symm))).ne hi.symm

open Polynomial in
lemma initial_value (w : PlaneWeight) (a : ℕ × ℕ) (c : ℝ) (hp : 0 < p.1) :
    w.initial 0 (wt w a) (monomial a.2 c) p = c * (p.1^a.1*p.2^a.2) := by
  unfold initial limitValue
  rw [ratio_level (show w.level 0 a.1 a.2 = wt w a from rfl),
    add_assoc,add_sub_cancel_left,Real.rpow_add hp,Real.rpow_natCast,
    Real.rpow_mul_natCast hp.le,eval_monomial,div_pow]
  have ht := Real.rpow_pos_of_pos hp (w.ratio w.y)
  field_simp

end Monom
end FastSector

end STLC3
