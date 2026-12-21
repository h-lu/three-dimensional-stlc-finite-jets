/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AnalyticScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Scale
open Tame.Preparation
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f g : ℝ → E} {x : E} {k n : ℕ} {M N : Value tiny}

lemma grain_mono (hn : n ≤ k) : grain^k ≤ grain^n :=
  pow_le_pow_of_le_one grain_pos.le (by
    simpa [abs_of_pos grain_pos] using grain_small.le) hn

lemma grain_below (h : n ≤ k) : grain^k ≲ₐ grain^n :=
  below (pow_nonneg grain_pos.le _) (grain_mono h)

lemma grain_later (h : n < k) : grain^k ≪ₐ grain^n := by
  apply (grain_below h).faint
  rw [pow_succ']
  exact grain_small.bounded _

lemma grain_order (h : AnalyticAt ℝ f 0) :
    mag tiny f ≲ₐ grain^k ↔ ∃ v, Leading k f v := by
  refine ⟨fun he => ?_,fun ⟨_,hv⟩ => mag_scale hv⟩
  by_cases hz : ∀ᶠ s in 𝓝 (0:ℝ), f s = 0
  · exact ⟨0,(Leading.zero k).congr (EventuallyEq.symm hz)⟩
  obtain ⟨n,v,hv,hn⟩ := Leading.exists_of_nonzero h hz
  rcases le_or_gt k n with ha|ha
  · exact hn.lower ha
  exact ((grain_later ha).not_ge (pow_ne_zero _ grain_pos.ne') ((mag_lower hn hv).trans he)).elim

lemma grain_next (h : AnalyticAt ℝ f 0) :
    mag tiny f ≪ₐ grain^k ↔ mag tiny f ≲ₐ grain^(k+1) := by
  refine ⟨fun he => ?_,fun hh => hh.faint (grain_later (Nat.lt_succ_self _))⟩
  obtain ⟨v,hv⟩ := (grain_order h).mp he.weak
  by_cases hz : v = 0
  · subst v
    exact (grain_order h).mpr hv.upgrade
  exact (he.not_ge (pow_ne_zero _ grain_pos.ne') (mag_lower hv hz)).elim

lemma bounded_order (h : AnalyticAt ℝ f 0) (hf : mag tiny f ≠ 0) :
    ∃ k : ℕ, mag tiny f ≲ₐ grain^k ∧ grain^k ≲ₐ mag tiny f := by
  have hn : ¬∀ᶠ s in 𝓝 (0:ℝ), f s = 0 := by
    intro he
    apply hf
    exact along_eq.mpr ((tiny_limit.eventually he).mono fun _ e => by
      change ‖_‖ = 0
      exact norm_eq_zero.mpr e)
  obtain ⟨k,v,hv,hk⟩ := Leading.exists_of_nonzero h hn
  exact ⟨k,mag_scale hk,mag_lower hk hv⟩

/-- An arbitrary family of analytic arcs admits a largest asymptotic
size. The assertion uses the well-order on integral vanishing orders. -/
lemma highest {ι : Type} [Nonempty ι] {F : ι → ℝ → E}
    (h : ∀ i, AnalyticAt ℝ (F i) 0) :
    ∃ i, ∀ j, mag tiny (F j) ≲ₐ mag tiny (F i) := by
  classical
  by_cases hz : ∀ i, mag tiny (F i) = 0
  · exact ⟨Classical.arbitrary _,fun j => (hz j).symm ▸ no_size _⟩
  push Not at hz
  let P (k : ℕ) := ∃ i, grain^k ≲ₐ mag tiny (F i)
  have he : ∃ k, P k := by
    obtain ⟨i,hi⟩ := hz
    obtain ⟨k,_,hk⟩ := bounded_order (h i) hi
    exact ⟨k,i,hk⟩
  obtain ⟨i,hi⟩ := Nat.find_spec he
  refine ⟨i,fun j => ?_⟩
  by_cases hj : mag tiny (F j) = 0
  · rw [hj]; exact no_size _
  obtain ⟨k,ha,hb⟩ := bounded_order (h j) hj
  exact ha.trans ((grain_below (Nat.find_min' he (show P k from ⟨j,hb⟩))).trans hi)

end Scale
end STLC3
