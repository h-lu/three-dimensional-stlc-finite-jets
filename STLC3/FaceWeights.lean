/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TaylorFamily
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

def ratio (w : PlaneWeight) (k : ℕ) : ℝ := (k:ℝ)/w.x

def level (w : PlaneWeight) (δ k l : ℕ) : ℕ := δ + w.x*k + w.y*l

def Allows (w : PlaneWeight) (δ L : ℕ) (f : ℝ × ℝ → ℝ) :=
  ∀ k l, cell f k l ≠ 0 → L ≤ w.level δ k l

structure Face (w : PlaneWeight) (δ L : ℕ) (f : ℝ × ℝ → ℝ) (p : ℝ[X]) : Prop where
  read : ∀ k l, w.level δ k l = L → p.coeff l = cell f k l
  used : ∀ l, p.coeff l ≠ 0 → ∃ k, w.level δ k l = L

lemma ratio_pos (w : PlaneWeight) {k : ℕ} (hk : 0 < k) : 0 < w.ratio k :=
  div_pos (by exact_mod_cast hk) (by exact_mod_cast w.positive)

lemma ratio_x (w : PlaneWeight) : w.ratio w.x = 1 :=
  div_self (by exact_mod_cast w.positive.ne')

lemma ratio_add (w : PlaneWeight) (i j : ℕ) : w.ratio (i+j) = w.ratio i + w.ratio j := by
  rw [ratio,Nat.cast_add,add_div]; rfl

lemma ratio_level (h : w.level δ k l = L) :
    w.ratio L = w.ratio δ + k + w.ratio w.y*l := by
  subst L
  have hx : (w.x:ℝ) ≠ 0 := by exact_mod_cast w.positive.ne'
  unfold level ratio
  push_cast
  field_simp

lemma level_next (w : PlaneWeight) (δ k l : ℕ) :
    w.level (δ+w.x) k l = w.level δ (k+1) l := by
  unfold level; ring

lemma level_inj {k' : ℕ} (he : w.level δ k l = w.level δ k' l) : k = k' :=
  Nat.eq_of_mul_eq_mul_left w.positive (Nat.add_left_cancel (Nat.add_right_cancel he))

lemma level_fst {l' : ℕ} (he : w.level δ k l = w.level δ k l') : l = l' :=
  Nat.eq_of_mul_eq_mul_left w.ypos (Nat.add_left_cancel he)

lemma Allows.next (h : w.Allows δ L f) : w.Allows (δ+w.x) L (tail f) := by
  intro k l he
  rw [level_next]
  exact h (k+1) l he

lemma Face.none (h : L < δ) (w : PlaneWeight) (f : ℝ × ℝ → ℝ) : w.Face δ L f 0 := by
  constructor
  · intro k l he
    unfold level at he; omega
  simp

lemma Face.zero_row (hp : w.Face δ L f p) (he : ∀ᶠ y in 𝓝 0, row f k y = 0)
    (hl : w.level δ k l = L) : p.coeff l = 0 := (hp.read _ _ hl).trans (row_zero he _)

lemma Face.term (hp : w.Face δ L f p) (hl : w.level δ k l = L)
    (hc : cell f k l ≠ 0) : p ≠ 0 := by
  intro he
  apply hc
  rw [← hp.read _ _ hl,he,coeff_zero]

end FastSector.PlaneWeight

end STLC3
