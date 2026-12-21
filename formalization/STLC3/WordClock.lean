/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TurnSources
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Times
open Hierarchy.Family.Visit
variable {m n : ℕ} {t : Times n} {j k : Fin n} {x y r s : ℝ} {a d : ℕ}

/-- Actual elapsed time before a slot. Adjacent slots can have the
same time when durations vanish. -/
def tick (t : Times n) (a : ℕ) : ℝ := ∑ j, first a t j

@[simp] lemma tick_zero (t : Times n) : tick t 0 = 0 := by simp [tick,first]
@[simp] lemma tick_last (t : Times n) : tick t n = ∑ j, t j := by
  simp [tick,first]

lemma spent_sum (j : Fin n) (t : Times n) (r : ℝ) :
    ∑ l, spent j t r l = tick t j.val + r := by
  simp [spent,tick,unit_apply,Finset.sum_add_distrib]

lemma tick_next (t : Times n) (j : Fin n) : tick t (j.val+1) = tick t j.val + t j := by
  have he : first (j.val+1) t = spent j t (t j) := by
    ext l
    rw [spent_eq,first]
    rcases lt_trichotomy l j with h|rfl|h
    · rw [ite_eq_left h,ite_eq_left (Nat.lt_succ_of_lt h)]
    · simp
    rw [ite_eq_right h.not_gt,ite_eq_right h.ne',ite_eq_right (not_lt.mpr h)]
  unfold tick
  rw [he,spent_sum]
  rfl

lemma tick_mono (ht : 0 ≤ t) : Monotone (tick t) := by
  intro a d h
  apply Finset.sum_le_sum
  intro j _
  unfold first
  split
  next hj => rw [ite_eq_left (hj.trans_le h)]
  split
  · exact ht _
  exact le_rfl

lemma tick_nonneg (ht : 0 ≤ t) (d : ℕ) : 0 ≤ tick t d := by
  simpa using tick_mono ht (Nat.zero_le d)

lemma tick_right (hx : x ∈ Ico 0 (∑ j, t j)) :
    ∃ j : Fin n, x ∈ Ico (tick t j.val) (tick t j.val+t j) := by
  classical
  have he : ∃ a, x < tick t a := ⟨n,by rw [tick_last]; exact hx.2⟩
  have hn := Nat.find_min' he (show x < tick t n by rw [tick_last]; exact hx.2)
  have hh := Nat.find_spec he
  have hp : 0 < Nat.find he := Nat.pos_of_ne_zero fun h =>
    hx.1.not_gt (by rwa [h,tick_zero] at hh)
  let j : Fin n := ⟨Nat.find he-1,by omega⟩
  have hz : j.val+1 = Nat.find he := Nat.sub_add_cancel hp
  refine ⟨j,le_of_not_gt (Nat.find_min he (by omega)),?_⟩
  rwa [← tick_next,hz]

lemma tick_left (hx : x ∈ Ioc 0 (∑ j, t j)) :
    ∃ j : Fin n, x ∈ Ioc (tick t j.val) (tick t j.val+t j) := by
  classical
  have he : ∃ a, x ≤ tick t a := ⟨n,by rw [tick_last]; exact hx.2⟩
  have hn := Nat.find_min' he (show x ≤ tick t n by rw [tick_last]; exact hx.2)
  have hh := Nat.find_spec he
  have hp : 0 < Nat.find he := Nat.pos_of_ne_zero fun h =>
    hx.1.not_ge (by rwa [h,tick_zero] at hh)
  let j : Fin n := ⟨Nat.find he-1,by omega⟩
  have hz : j.val+1 = Nat.find he := Nat.sub_add_cancel hp
  refine ⟨j,lt_of_not_ge (Nat.find_min he (by omega)),?_⟩
  rwa [← tick_next,hz]

def allocation (t : Times n) (x : ℝ) : Times n :=
  fun j => min (t j) (max 0 (x-tick t j.val))

lemma allocation_cont (t : Times n) : Continuous (allocation t) :=
  continuous_pi fun _ => continuous_const.min
    (continuous_const.max (continuous_id.sub continuous_const))

lemma allocation_bound (ht : 0 ≤ t) (x : ℝ) :
    0 ≤ allocation t x ∧ allocation t x ≤ t :=
  ⟨fun j => le_min (ht j) (le_max_left _ _),fun _ => min_le_left _ _⟩

lemma allocation_eq (ht : 0 ≤ t) (hr : r ∈ Icc 0 (t j)) :
    allocation t (tick t j.val+r) = spent j t r := by
  ext k
  rw [spent_eq,allocation]
  rcases lt_trichotomy k j with h|rfl|h
  · have he := tick_mono ht (show k.val+1 ≤ j.val from h)
    rw [tick_next] at he
    rw [ite_eq_left h,min_eq_left (le_max_of_le_right (by linarith [hr.1]))]
  · simp [max_eq_right hr.1,min_eq_right hr.2]
  have he := tick_mono ht (show j.val+1 ≤ k.val from h)
  rw [tick_next] at he
  rw [ite_eq_right h.not_gt,ite_eq_right h.ne',max_eq_left (by linarith [hr.2]),min_eq_right (show 0 ≤ t k from ht k)]

lemma allocation_range (ht : 0 ≤ t) (hx : x ∈ Icc (tick t j.val) (tick t j.val+t j)) :
    allocation t x = spent j t (x-tick t j.val) := by
  have hr : x-tick t j.val ∈ Icc 0 (t j) := ⟨sub_nonneg.mpr hx.1,by linarith [hx.2]⟩
  simpa only [add_sub_cancel] using allocation_eq ht hr

lemma allocation_sum (ht : 0 ≤ t) (hx : x ∈ Icc 0 (∑ j, t j)) :
    ∑ k, allocation t x k = x := by
  rcases hx.1.eq_or_lt with he|hp
  · subst x
    have h (j : Fin n) : allocation t 0 j = 0 := by
      rw [allocation,max_eq_left (sub_nonpos.mpr (tick_nonneg ht _)),min_eq_right (show 0 ≤ t j from ht j)]
    simp [h]
  obtain ⟨j,hj⟩ := tick_left (t := t) ⟨hp,hx.2⟩
  rw [allocation_range ht (Ioc_subset_Icc_self hj),spent_sum,add_sub_cancel]

end Times
end STLC3
