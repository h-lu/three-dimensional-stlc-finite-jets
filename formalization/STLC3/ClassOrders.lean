/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PowerAlternatives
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

variable {k n : ℕ}

lemma powers_le (hx : x ≪ₐ 1) (h : k ≤ n) : x^n ≲ₐ x^k := by
  rcases h.eq_or_lt with rfl|hh
  · exact same _
  exact (less_power hx hh).weak

lemma powers_lt_iff (hx : x ≪ₐ 1) (hn : x ≠ 0) :
    x^n ≪ₐ x^k ↔ k < n :=
  ⟨fun h => lt_of_not_ge fun he => h.not_ge (pow_ne_zero _ hn) (powers_le hx he),less_power hx⟩

lemma powers_le_iff (hx : x ≪ₐ 1) (hn : x ≠ 0) :
    x^n ≲ₐ x^k ↔ k ≤ n :=
  ⟨fun h => le_of_not_gt fun he => (less_power hx he).not_ge (pow_ne_zero _ hn) h,powers_le hx⟩

end Scale

namespace FastSector
open MonotoneChart Turn Crossing
variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
    {u v w : Plane} {q : State} {p r : State → ℝ} {c : ℝ}

variable {U V : Direction F X} {a b : FastLabel F X}

variable {S : Set State}

variable {H : Fan F X} {M : Set (FastLabel F X)}

namespace View
variable (V : View H)
open Fan

open Scale Tame.Preparation
variable {Q : ℝ → State}

variable {k n : ℕ} {I : List (Label m)} {ν : Power}


lemma vertical_finite (hy : V.width Q ≠ 0) (h : V.Vertical i Q) :
    ∃ k, V.order i = some k := by
  cases he : V.order i with
  | some k => exact ⟨k,rfl⟩
  | none =>
    rw [Vertical,V.size_inf he,mul_zero] at h
    exact (hy (h.elim (fun e => e.2.weak.zero) (fun e => e.2.weak.zero))).elim

lemma ordered_classes (hx : V.rad Q ≠ 0) (ht : V.rad Q ≪ₐ 1)
    (hi : V.Horizontal i Q) (hj : V.Vertical j Q)
    (hk : V.order i = some k) (hn : V.order j = some n) :
    n ≤ k ∧ (X.vertex j 0 ≠ 0 → n < k) := by
  have h := hi.2
  rw [V.size_fin hk,← pow_succ'] at h
  rcases hj with ⟨hj,he⟩|⟨hj,he⟩
  · rw [V.size_fin hn,← pow_succ'] at he
    have he' := (powers_lt_iff ht hx).mp (h.trans he.weak)
    exact ⟨by omega,fun _ => by omega⟩
  rw [V.size_fin hn] at he
  have he' := (powers_lt_iff ht hx).mp (h.trans he.weak)
  exact ⟨by omega,fun h => (h hj).elim⟩

lemma vertical_not_long (hy : V.width Q ≠ 0) (h : V.Vertical i Q) :
    ¬ V.FitsLong i Q := by
  intro he
  rcases h with ⟨hf,hh⟩|⟨hs,hh⟩
  · exact (hh.trans (he.1 hf).weak).not_ge hy (same _)
  exact (hh.trans (he.2 hs)).not_ge hy (same _)

end View
end FastSector
end STLC3
