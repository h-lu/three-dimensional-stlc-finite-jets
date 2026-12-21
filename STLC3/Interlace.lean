/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WalkAvoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Crossing
variable {a b t u v x y z T σ : ℝ} {g h p q : ℝ → ℝ} {s : Set ℝ}

/-- Between consecutive zeros of the second coordinate a zero of the
first must intervene. The endpoints themselves do not count. -/
def Separated (T : ℝ) (p q : ℝ → ℝ) :=
  ∀ x y, 0 < x → x < y → y ≤ T → q x = 0 → q y = 0 →
    ∃ t ∈ Ioo x y, p t = 0

/-- One-sided sign data include the full crossings at switches. -/
def Up (T : ℝ) (p q : ℝ → ℝ) :=
  ∀ x ∈ Ioc 0 T, q x = 0 →
    (∀ᶠ t in 𝓝[<] x, p t*q t < 0) ∧
    (x < T → ∀ᶠ t in 𝓝[>] x, 0 < p t*q t)

theorem increasing (h : Up T p q) (hc : Continuous (fun t => p t*q t))
    (hx : 0 < x) (hxy : x < y) (hy : y ≤ T)
    (hp : ∀ t ∈ Ioo x y, p t ≠ 0) (hl : q x = 0) (hr : q y = 0) : False := by
  have hs : IsClosed ({t | 0 ≤ p t*q t} ∩ Icc x y) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le continuousOn_const hc.continuousOn
  have hh : Icc x y ⊆ {t | 0 ≤ p t*q t} := by
    apply hs.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset (by simp [hl])
    intro t ht hi
    have hn : 0 ≤ p t*q t := hi (right_mem_Icc.mpr ht.1)
    rcases hn.eq_or_lt with he|he
    · have hq : q t = 0 := by
        rcases ht.1.eq_or_lt with rfl|ht'
        · exact hl
        exact (mul_eq_zero.mp he.symm).resolve_left (hp _ ⟨ht',ht.2⟩)
      exact ((h _ ⟨hx.trans_le ht.1,ht.2.le.trans hy⟩ hq).2 (ht.2.trans_le hy)).mono
        fun _ hh => hh.le
    exact (hc.continuousAt.tendsto.eventually_const_le he).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,ht'⟩ := ((h y ⟨hx.trans hxy,hy⟩ hr).1.and
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT hxy))).exists
  exact ht.not_ge (hh (Ioo_subset_Icc_self ht'))

lemma Up.separated (h : Up T p q) (hc : Continuous (fun t => p t*q t)) :
    Separated T p q := by
  intro x y hx hxy hy hl hr
  by_contra! hn
  exact increasing h hc hx hxy hy hn hl hr

lemma Separated.cancel (h : Separated T (fun t => σ*p t) q) (hσ : σ ≠ 0) :
    Separated T p q := by
  intro x y hx hxy hy hl hr
  obtain ⟨t,ht,he⟩ := h x y hx hxy hy hl hr
  exact ⟨t,ht,(mul_eq_zero.mp he).resolve_left hσ⟩

end Crossing
end STLC3
