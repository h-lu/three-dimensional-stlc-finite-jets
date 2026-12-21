/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Jump
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Sturm
open Polynomial

variable {x : ℝ} {p q r : ℝ[X]}

/-- Twice the local Cauchy index of q/p. The zero polynomial in either
entry is assigned index zero. -/
def loc (x : ℝ) (p q : ℝ[X]) :=
  if p ≠ 0 ∧ q ≠ 0 ∧ rootMultiplicity x q < rootMultiplicity x p then jump x (p*q) else 0

@[simp] lemma loc_zero_left (x : ℝ) (q : ℝ[X]) : loc x 0 q = 0 := by simp [loc]
@[simp] lemma loc_zero_right (x : ℝ) (p : ℝ[X]) : loc x p 0 = 0 := by simp [loc]

lemma loc_ne (hp : p.eval x ≠ 0) (q : ℝ[X]) : loc x p q = 0 := by
  simp [loc,rootMultiplicity_eq_zero (show ¬p.IsRoot x from hp)]

lemma loc_root (hp : p.eval x = 0) (hq : q.eval x ≠ 0) :
    loc x p q = jump x (p*q) := by
  by_cases h : p = 0
  · simp [h]
  have hq' : q ≠ 0 := fun h => hq (by simp [h])
  have hi : rootMultiplicity x q < rootMultiplicity x p := by
    rw [rootMultiplicity_eq_zero (show ¬q.IsRoot x from hq)]
    exact (rootMultiplicity_pos h).mpr hp
  simp [loc,h,hq',hi]

lemma loc_cancel (hr : r ≠ 0) (x : ℝ) (p q : ℝ[X]) :
    loc x (r*p) (r*q) = loc x p q := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  have h₁ := mul_ne_zero hr hp
  have h₂ := mul_ne_zero hr hq
  simp only [loc,ne_eq,not_false_eq_true,true_and,h₁,h₂,hp,hq,rootMultiplicity_mul h₁,rootMultiplicity_mul h₂,
    add_lt_add_iff_left,show r*p*(r*q) = r*r*(p*q) by ring,jump_square x hr]

lemma cancel_induction (x : ℝ) (R : ℝ[X] → ℝ[X] → Prop)
    (hz : ∀ q, R 0 q) (ha : ∀ p q, p.eval x ≠ 0 → R p q)
    (hb : ∀ p q, p.eval x = 0 → q.eval x ≠ 0 → R p q)
    (hm : ∀ p q r, r ≠ 0 → R p q → R (r*p) (r*q)) (p q : ℝ[X]) : R p q := by
  suffices ∀ n, ∀ p q : ℝ[X], p.natDegree ≤ n → R p q from this _ _ _ le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p q hn
    by_cases hp : p = 0
    · exact hp.symm ▸ hz q
    by_cases h₁ : p.eval x = 0
    · by_cases h₂ : q.eval x = 0
      · obtain ⟨a,rfl⟩ := dvd_iff_isRoot.mpr (show p.IsRoot x from h₁)
        obtain ⟨b,rfl⟩ := dvd_iff_isRoot.mpr (show q.IsRoot x from h₂)
        rw [natDegree_mul (X_sub_C_ne_zero x) (right_ne_zero_of_mul hp),natDegree_X_sub_C] at hn
        exact hm a b _ (X_sub_C_ne_zero x) (ih a.natDegree (by omega) a b le_rfl)
      · exact hb _ _ h₁ h₂
    · exact ha _ _ h₁

lemma loc_symm (x : ℝ) (p q : ℝ[X]) :
    loc x p q + loc x q p = jump x (p*q) := by
  apply cancel_induction x (fun p q => loc x p q + loc x q p = jump x (p*q)) _ _ _ _ p q
  · intro q; simp
  · intro p q hp
    rw [loc_ne hp,zero_add]
    by_cases hq : q.eval x = 0
    · rw [loc_root hq hp,mul_comm q]
    · rw [loc_ne hq,jump_ne (by rw [eval_mul]; exact mul_ne_zero hp hq)]
  · intro p q hp hq
    rw [loc_ne hq,add_zero,loc_root hp hq]
  · intro p q r hr h
    rw [loc_cancel hr,loc_cancel hr,show r*p*(r*q) = r*r*(p*q) by ring,jump_square x hr]
    exact h

lemma loc_add (x : ℝ) (p q a : ℝ[X]) : loc x p (q+a*p) = loc x p q := by
  apply cancel_induction x (fun p q => loc x p (q+a*p) = loc x p q) _ _ _ _ p q
  · intro q; simp
  · intro p q hp
    rw [loc_ne hp,loc_ne hp]
  · intro p q hp hq
    have he : (q+a*p).eval x = q.eval x := by simp [hp]
    have hn := he.trans_ne hq
    rw [loc_root hp hn,loc_root hp hq,jump,jump,right_mul,right_mul,left_mul,left_mul,
      right_ne hn,left_ne hn,he,right_ne hq,left_ne hq]
  · intro p q r hr h
    rw [show r*q+a*(r*p) = r*(q+a*p) by ring,loc_cancel hr,loc_cancel hr]
    exact h

lemma loc_scale (x : ℝ) (p q : ℝ[X]) {a : ℝ} (ha : 0 < a) :
    loc x p (C a * q) = loc x p q := by
  have hc := C_ne_zero.mpr ha.ne'
  by_cases hq : q = 0
  · simp [hq]
  have he : sgn a = 1 := by rw [sgn,sign_pos ha,SignType.coe_one]
  have hv : (C a).eval x ≠ 0 := by simpa using ha.ne'
  have h₁ : jump x (p*(C a*q)) = jump x (p*q) := by
    rw [mul_left_comm,jump,right_mul,left_mul,right_ne hv,left_ne hv,eval_C,he,one_mul,one_mul]
    rfl
  have hm := mul_ne_zero hc hq
  simp only [loc,ne_eq,not_false_eq_true,true_and,h₁,hq,hm,rootMultiplicity_mul hm,rootMultiplicity_C,zero_add]


lemma loc_query (hp : p ≠ 0) (h : p.eval x = 0) (g : ℝ[X]) :
    loc x p (derivative p * g) = 2 * sgn (g.eval x) := by
  have hp' : p.IsRoot x := h
  have h₁ := (rootMultiplicity_pos hp).mpr hp'
  have hn : (rootMultiplicity x p : ℝ) ∈ nonZeroDivisors ℝ :=
    mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast h₁.ne')
  have hd := derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors hp' hn
  by_cases hg : g.eval x = 0
  · rw [hg,sgn_zero,mul_zero]
    by_cases hq : derivative p * g = 0
    · rw [hq,loc_zero_right]
    have hm := rootMultiplicity_mul (x := x) hq
    have hu := (rootMultiplicity_pos (right_ne_zero_of_mul hq)).mpr
      (show g.IsRoot x from hg)
    unfold loc
    exact ite_eq_right (fun h => by omega)
  · have hd' : derivative p ≠ 0 := by
      intro hn
      have hhe := right_deriv hp h
      rw [hn,zero_mul,right_zero] at hhe
      exact zero_ne_one hhe
    have hg' : g ≠ 0 := fun hz => hg (by simp [hz])
    have hq := mul_ne_zero hd' hg'
    have hm := rootMultiplicity_mul (x := x) hq
    have hg₀ := rootMultiplicity_eq_zero (show ¬g.IsRoot x from hg)
    have hlt : rootMultiplicity x (derivative p * g) < rootMultiplicity x p := by omega
    rw [loc,ite_eq_left ⟨hp,hq,hlt⟩,jump_deriv hp h g hg]

end Sturm
end STLC3
