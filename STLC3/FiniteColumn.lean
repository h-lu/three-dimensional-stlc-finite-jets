/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RawPatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {a b c x y C D e : ℝ} {α β f g : ℝ → ℝ} {d : ℕ} {Z Y : ℕ → ℝ → ℝ}

/-- Level j is the pairing of order j+1. The tail estimate therefore
starts at level 1 and is available for both starting levels. -/
structure Column (Z : ℕ → ℝ → ℝ) (d : ℕ) (α f : ℝ → ℝ) (C D e a b : ℝ) : Prop where
  le : a ≤ b
  pos : 0 ≤ C
  last : 0 ≤ D
  nn : 0 ≤ e
  alpha : IntervalIntegrable α volume a b
  an : ∀ t ∈ Icc a b, 0 ≤ α t
  bound : BddAbove ((fun t => |f t|) '' Icc a b)
  analytic : ∀ j < d+2, ∀ t ∈ Icc a b, AnalyticAt ℝ (Z j) t
  shift : ∀ j < d+2, ∀ t ∈ Icc a b,
    |deriv (Z j) t - α t * Z (j+1) t| ≤ C*(|Z j t|+α t*|f t|+e)
  tail : ∀ t ∈ Icc a b, ∀ L : ℝ, (∀ j : Fin (d+1), |Z (j.val+1) t| ≤ L) →
    |α t*Z (d+2) t| ≤ D*L

def capped (d : ℕ) (Z : ℕ → ℝ → ℝ) (j : ℕ) := if j < d+2 then Z j else 0

namespace Column
variable (h : Column Z d α f C D e a b)
include h

lemma step {k j : ℕ} (hk : k ≤ 1) (hj : j < d+2-k) {t : ℝ} (ht : t ∈ Icc a b)
    (L : ℝ) (hl : ∀ i ≤ j, |capped d Z (i+k) t| ≤ L) :
    |deriv (Z (j+k)) t - α t * capped d Z (j+1+k) t| ≤
      (C+D)*(L+α t*|f t|+e) := by
  have hi : j+k < d+2 := by omega
  have hm := hl j le_rfl
  rw [capped,ite_eq_left hi] at hm
  have he := (h.shift _ hi _ ht).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_left hm _) _) h.pos)
  have ha := mul_nonneg (h.an t ht) (abs_nonneg (f t))
  have hb : L ≤ L+α t*|f t|+e := (le_add_of_nonneg_right ha).trans
    (le_add_of_nonneg_right h.nn)
  have hL := (abs_nonneg _).trans hm
  rw [add_mul,show j+1+k = j+k+1 by omega,capped]
  split_ifs with hne
  · exact he.trans (le_add_of_nonneg_right (mul_nonneg h.last (hL.trans hb)))
  have ht' := h.tail _ ht L (fun i => by
    have hh := hl (i.val+1-k) (by omega)
    rw [show i.val+1-k+k=i.val+1 by omega,capped,ite_eq_left (by omega)] at hh
    exact hh)
  rw [show j+k+1=d+2 by omega] at he
  simp only [Pi.zero_apply,mul_zero,sub_zero]
  simpa only [sub_add_cancel] using (abs_add_le
    (deriv (Z (j+k)) t - α t * Z (d+2) t) (α t * Z (d+2) t)).trans
      (add_le_add he (ht'.trans (mul_le_mul_of_nonneg_left hb h.last)))

theorem raw (k : ℕ) (hk : k ≤ 1) :
    Raw (fun j => capped d Z (j+k)) (d+2-k) α f (C+D) e a b := by
  refine ⟨h.le,add_nonneg h.pos h.last,h.nn,h.alpha,?_,h.bound,?_,?_,?_⟩
  · exact (ae_restrict_mem measurableSet_Icc).mono fun t ht => h.an t ht
  · intro j hj
    have hi : j+k < d+2 := by omega
    rw [capped,ite_eq_left hi]
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le h.le]
    exact fun t ht => (h.analytic _ hi _ ht).contDiffAt.contDiffWithinAt
  · rw [capped,ite_eq_right (by omega)]
  intro j hj
  have hi : j+k < d+2 := by omega
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  refine ⟨deriv (Z (j+k)) t,?_,h.step hk hj ht⟩
  rw [capped,ite_eq_left hi]
  exact (h.analytic _ hi _ ht).differentiableAt.hasDerivAt

end Column
end IntervalChain
end STLC3
