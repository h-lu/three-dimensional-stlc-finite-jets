/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ModeContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open MonotoneChart Transport Transport.Sheet PlaneWeight
variable {ν m d x y u r : ℝ} {q p : Space} {t : ℕ}

namespace Mode
open Polynomial
variable (A B E : Mode)
variable {s : Set ℝ} {P : Polynomial ℝ} {ι : Type} {M : ι → Mode} {a b c : ι}
variable {X Y Z : Space}


def Ordered (x y z w : ℝ) := (x < y ∧ y ≤ z ∧ z < w) ∨ (w < z ∧ z ≤ y ∧ y < x)

lemma Ordered.trans {z w e f : ℝ} (h : Ordered x y z w) (k : Ordered z w e f) :
    Ordered x y e f := by
  rcases h with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩ <;> rcases k with ⟨k₁,k₂,k₃⟩|⟨k₁,k₂,k₃⟩
  · exact .inl ⟨h₁,h₂.trans (h₃.le.trans k₂),k₃⟩
  · exact (h₃.asymm k₃).elim
  · exact (h₁.asymm k₁).elim
  exact .inr ⟨k₁,k₂.trans (h₁.le.trans h₂),h₃⟩

lemma Ordered.ne {z w : ℝ} (h : Ordered x y z w) : x ≠ z := by
  rcases h with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
  · exact (h₁.trans_le h₂).ne
  exact (h₂.trans_lt h₃).ne'

namespace Regular
variable (H : Regular M ν m s)
include H

lemma slope_pair (hx : X.1 ∈ s) (hy : Y.1 ∈ s)
    (ha : (M a).Hit ν X) (hb : (M b).Hit ν X)
    (hb' : (M b).Hit ν Y) (hc : (M c).Hit ν Y)
    (hin : ((M b).force (M a) ν m).eval X.1 > 0)
    (h₁ : 0 < (M b).diff (M a) ν Y.1 Y.2.1)
    (h₂ : 0 < (M b).diff (M c) ν X.1 X.2.1) :
    (0 < (M a).slope (M b) ∧ 0 < (M b).slope (M c)) ∨
    (0 < (M c).slope (M b) ∧ 0 < (M b).slope (M a)) := by
  let P := (M b).triple (M a) (M c) ν
  have ex : P.eval X.1 = (M b).slope (M a) * (M b).diff (M c) ν X.1 X.2.1 := by
    unfold P
    rw [triple_eq _ _ _ _ _ X.2.1,hb.contact ha,mul_zero,sub_zero]
  have ey : P.eval Y.1 = -((M b).slope (M c) * (M b).diff (M a) ν Y.1 Y.2.1) := by
    unfold P
    rw [triple_eq _ _ _ _ _ Y.2.1,hb'.contact hc,mul_zero,zero_sub]
  rcases lt_or_gt_of_ne (H.contact_slope hx hb ha hin.ne') with hl|hl
  · have e : P.eval X.1 < 0 := by rw [ex]; exact mul_neg_of_neg_of_pos hl h₂
    have e' : P.eval Y.1 < 0 := (H.tr b a c).neg hx e hy
    rw [ey,neg_lt_zero] at e'
    exact .inl ⟨by rw [slope_swap]; exact neg_pos.mpr hl,pos_of_mul_pos_left e' h₁.le⟩
  have e : 0 < P.eval X.1 := by rw [ex]; exact mul_pos hl h₂
  have e' : 0 < P.eval Y.1 := (H.tr b a c).pos hx e hy
  rw [ey,neg_pos] at e'
  exact .inr ⟨by rw [slope_swap]; exact neg_pos.mpr (neg_of_mul_neg_left e' h₁.le),hl⟩

end Regular
end Mode
end FastSector

end STLC3
