/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LaurentGrid
public import STLC3.ContactSequence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

open Tame.Radius
variable {j k β : ℚ} {ε η : ℝ}

namespace ContactSequence
variable {H : ContactSequence A} {i l n d : ℕ} {c : ℝ}

def Bounded (H : ContactSequence A) := BddAbove (Set.range fun i => (H.k i:ℝ))

lemma Bounded.near (h : H.Bounded) (hε : 0 < ε) (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ ∀ j, (H.k j:ℝ) < H.k n + ε := by
  obtain ⟨y,⟨i,rfl⟩,hy⟩ := exists_lt_of_lt_csSup
    (Set.range_nonempty (fun i => (H.k i:ℝ))) (sub_lt_self _ hε)
  refine ⟨max m i,le_max_left ..,?_⟩
  intro j
  have hh := le_csSup h (Set.mem_range_self j)
  have he : (H.k i:ℝ) ≤ H.k (max m i) := Rat.cast_mono (H.strict.monotone (le_max_right ..))
  linarith only [hh,hy,he]

/-- After any finite prefix there is a first term missed by a
prescribed denominator lattice. -/
lemma Bounded.miss (h : H.Bounded) (hd : 0 < d) (l : ℕ) :
    ∃ n : ℕ, l ≤ n ∧ ¬ Lattice d (H.k n) ∧ ∀ i, l ≤ i → i < n → Lattice d (H.k i) := by
  classical
  suffices he : ∃ n, l ≤ n ∧ ¬ Lattice d (H.k n) by
    exact ⟨Nat.find he,(Nat.find_spec he).1,(Nat.find_spec he).2,
      fun i hi hin => by_contra fun hh => Nat.find_min he hin ⟨hi,hh⟩⟩
  by_contra! he
  choose m hm using fun i => he (l+i) (Nat.le_add_right _ _)
  obtain ⟨B,hB⟩ := h
  obtain ⟨N,hN⟩ := exists_nat_gt (B*d)
  have hi : Function.Injective m := by
    intro i j hij
    have he := (hm i).trans ((congrArg (fun t : ℤ => (t:ℚ)/d) hij).trans (hm j).symm)
    exact Nat.add_left_cancel (H.strict.injective he)
  apply (Set.infinite_range_of_injective hi).not_finite
  apply (Set.finite_Icc (0:ℤ) (N:ℤ)).subset
  rintro _ ⟨i,rfl⟩
  have hd' : (0:ℝ) < d := by positivity
  have he : (m i : ℝ) = (H.k (l+i):ℝ)*d := by
    rw [hm,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,div_mul_cancel₀ _ hd'.ne']
  have hp : (0:ℝ) < (H.k (l+i):ℝ) := by exact_mod_cast H.pos (l+i)
  have hh := mul_le_mul_of_nonneg_right (hB (Set.mem_range_self (l+i))) hd'.le
  constructor
  · exact_mod_cast (show (0:ℝ) ≤ m i by rw [he]; positivity)
  · exact_mod_cast (show (m i:ℝ) ≤ N from he.le.trans (hh.trans hN.le))

lemma prefix_grid (hd : 0 < d) (hh : ∀ i, i < n → Lattice d (H.k i)) : OnGrid d (H.P n) := by
  induction n with
  | zero => rw [H.start]; exact OnGrid.zero _
  | succ n ih =>
    rw [H.step]
    exact (ih (fun i hi => hh i (Nat.lt_succ_of_lt hi))).add
      ((OnGrid.power hd (hh n (Nat.lt_succ_self n))).mul_const _)

lemma separate_grid (hd : 0 < d) (hn : ¬ Lattice d (H.k n))
    (hh : ∀ i, i < n → Lattice d (H.k i)) (hg : OnGrid d g) (hg' : one.known g)
    (hj : H.k n < j) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), r^(j:ℝ) < |g r-H.P (n+1) r| := by
  have hk := (H.pos n).trans hj
  rcases one.dichotomy (one.abs (one.sub hg' (H.puiseux (n+1)).known)) (Puiseux.power hk).known
      with he|he
  · have ht := higher_contact (c := 1) hj (by simpa using he :
      ∀ᶠ x in 𝓝[>] (0:ℝ), |g x - H.P (n+1) x| ≤ 1*x^(j:ℝ))
    apply False.elim
    apply hn
    apply (hg.sub (prefix_grid hd hh)).lattice hd (H.nonzero n)
    have ht' := ht.add_const (H.c n)
    rw [zero_add] at ht'
    apply ht'.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [H.step,shift,sub_add_eq_sub_sub,sub_div,
      mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hx _).ne',sub_add_cancel]
  exact he

end ContactSequence

end Study
end System
end STLC3
