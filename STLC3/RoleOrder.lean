/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TestLateral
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

namespace Report
variable (h : S.Report P₀) (hv : P₀.Valid)
include h hv


omit hv in
lemma distinct (hi : (i,true) ∈ P₀.roles) (hj : (j,false) ∈ P₀.roles) : i ≠ j := by
  rintro rfl
  have hh := h.horizontal hi
  have hv := h.lateral hj
  have he := hv.2.2 hh.1
  rw [Radial,size,hv.1,AxisChoice.size_some] at hh
  exact he.not_ge (mul_ne_zero h.xp.ne' (pow_ne_zero _ h.xp.ne')) hh.2.weak

omit hv in
lemma grade (hi : (i,true) ∈ P₀.roles) (hj : (j,false) ∈ P₀.roles) :
    S.size V i ≤ S.x^V.height j ∧ 0 ≤ S.size V i := by
  have he := (h.horizontal hi).2.ignore (h.lateral hj).2.1
  rw [size] at he ⊢
  cases ho : V.order i with
  | none =>
    change 0 ≤ _ ∧ 0 ≤ (0:Value tiny)
    exact ⟨pow_nonneg h.xp.le _,le_refl _⟩
  | some k =>
    rw [ho,AxisChoice.size_some,← pow_succ'] at he
    have hx := (le_abs_self _).trans_lt (h.toBasic.small.lt zero_lt_one)
    have hh : V.height j ≤ k := by
      by_contra! hh
      exact he.not_ge (pow_ne_zero _ h.xp.ne') (below (pow_nonneg h.xp.le _)
        (pow_le_pow_of_le_one h.xp.le hx.le hh))
    exact ⟨pow_le_pow_of_le_one h.xp.le hx.le hh,pow_nonneg h.xp.le _⟩

lemma axis_cross (hi : (i,true) ∈ P₀.roles) (hj : (j,false) ∈ P₀.roles)
    (hq : |S.Q C| ≤ 2*(a*C.l₀ j S)) :
    S.size V i * |S.py| ≤ 2*a/scalar tiny (C.speed (j,false)) := by
  rw [Q,Yp,abs_mul,C.sign_abs,one_mul,abs_mul,abs_of_pos h.yp,C.l_eq] at hq
  have hh := (h.grade hi hj).1
  apply (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans
  have hy := h.yp
  have hx := pow_pos h.xp (V.height j)
  have hp := scalar_pos (U := tiny) |>.mpr ((lt_of_le_of_ne (abs_nonneg _)
    (hv.speed hj).symm) : 0 < C.speed (j,false))
  rw [← C.speed_v] at hq
  field_simp at hq ⊢
  linarith

end Report
end Spot
end FastSector

end STLC3
