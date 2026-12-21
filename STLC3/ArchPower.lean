/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AxisDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Scale
variable {R : Type} [_root_.Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y z u v w a b c : R}

lemma Dominated.pow (h : x ≲ₐ y) (n : ℕ) : x^n ≲ₐ y^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul h

lemma Faint.pow (h : x ≪ₐ y) {n : ℕ} (hn : 0 < n) : x^n ≪ₐ y^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ',pow_succ']
  exact h.mul (h.weak.pow k)

lemma Dominated.root {n : ℕ} (h : x^n ≲ₐ y^n) (hn : 0 < n) : x ≲ₐ y := by
  by_cases hx : x = 0
  · rw [hx]; exact no_size _
  by_contra he
  exact ((smaller he).pow hn).not_ge (pow_ne_zero n hx) h

lemma Faint.root {n : ℕ} (h : x^n ≪ₐ y^n) : x ≪ₐ y := by
  by_cases hy : y = 0
  · subst y
    cases n with
    | zero =>
      rw [pow_zero,pow_zero] at h
      exact (h.not_ge one_ne_zero (same _)).elim
    | succ k =>
      rw [zero_pow (Nat.succ_pos k).ne'] at h
      rw [eq_zero_of_pow_eq_zero h.weak.zero]; exact no_cost _
  exact smaller (fun he => h.not_ge (pow_ne_zero n hy) (he.pow n))

end Scale


namespace Scale
open Tame.Preparation
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f g : ℝ → E} {x : E} {k n : ℕ} {M N : Value tiny}

variable {p u : ℝ → ℝ} {c : ℝ}

lemma eval_size (h : Leading k p c) (ht : Tendsto u (tiny : Filter ℝ) (𝓝 0)) :
    along tiny (p ∘ u) ≲ₐ (along tiny u)^k := by
  obtain ⟨g,hg,_,he⟩ := h
  have ha := mag_limit (hg.continuousAt.tendsto.comp ht)
  rw [mag_real,Dominated.abs_left] at ha
  have hh : along tiny (p ∘ u) = (along tiny u)^k * along tiny (g ∘ u) := by
    rw [← along_pow,← along_mul,along_eq]
    exact ht.eventually he
  rw [hh]
  exact (same _).mul_bound ha

lemma eval_unit (h : Leading k p c) (hc : c ≠ 0)
    (ht : Tendsto u (tiny : Filter ℝ) (𝓝 0)) :
    (along tiny u)^k ≲ₐ along tiny (p ∘ u) := by
  obtain ⟨g,hg,rfl,he⟩ := h
  have ha := mag_unit (hg.continuousAt.tendsto.comp ht) hc
  rw [mag_real,Dominated.abs_right] at ha
  have hh : along tiny (p ∘ u) = (along tiny u)^k * along tiny (g ∘ u) := by
    rw [← along_pow,← along_mul,along_eq]
    exact ht.eventually he
  rw [hh]
  simpa only [mul_one] using ha.mul_left ((along tiny u)^k)

end Scale
end STLC3
