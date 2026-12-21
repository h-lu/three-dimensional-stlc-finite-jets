/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.InOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

lemma radius_division {x y p : ℝ} {L : ℕ}
    (hx : 0 < x) (hp : 0 < p) (hy : y ≤ p) (hg : p ≤ (L:ℝ)^2*(y-x)) :
    ∃ n : ℕ, n ≤ L^2 ∧ (L:ℝ)^2*x < n*p ∧ (n:ℝ)*p ≤ (L:ℝ)^2*y := by
  let u := (L:ℝ)^2*x/p
  let n := ⌊u⌋₊ + 1
  have hu : 0 ≤ u := (div_nonneg (mul_nonneg (sq_nonneg _) hx.le) hp.le)
  have hn : (L:ℝ)^2*x < (n:ℝ)*p := by
    exact (div_lt_iff₀ hp).mp (by simpa only [n,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one u)
  have hz : (n:ℝ)*p ≤ (L:ℝ)^2*y := by
    have hh := (le_div_iff₀ hp).mp (Nat.floor_le hu)
    rw [mul_sub] at hg
    rw [show (n:ℝ) = (⌊u⌋₊:ℝ)+1 by simp [n],add_mul,one_mul]
    linarith
  have ht := hz.trans (mul_le_mul_of_nonneg_left hy (sq_nonneg _))
  exact ⟨n,by exact_mod_cast le_of_mul_le_mul_right ht hp,hn,hz⟩

lemma radius_strict {x y p : ℝ} {L d e : ℕ} (hx : x ≤ y)
    (hb : p ≤ L*y) (hr : (L:ℝ)^2*(y-x) < p)
    (hd : d ≤ L) (he : e < d) : (e:ℝ)*y < d*x := by
  have hp : (0:ℝ) < L := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (Nat.zero_le e |>.trans_lt he) hd)
  have hf : (L:ℝ)*(y-x) < y := by
    apply lt_of_mul_lt_mul_left _ hp.le
    rw [← mul_assoc,← sq]
    exact hr.trans_le hb
  have hg := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd)
    (sub_nonneg.mpr hx)).trans_lt hf
  have hy := (mul_nonneg hp.le (sub_nonneg.mpr hx)).trans hf.le
  have hh := mul_le_mul_of_nonneg_right (show (e:ℝ)+1 ≤ d by exact_mod_cast he) hy
  rw [add_mul,one_mul] at hh
  rw [mul_sub] at hg
  linarith

end STLC3
