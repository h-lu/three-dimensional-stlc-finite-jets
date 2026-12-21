/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CrossCut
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

variable {n : ℕ}

def Few (T : ℝ) (p : ℝ → ℝ) (n : ℕ) :=
  ∃ s : Finset ℝ, s.card ≤ n ∧ ∀ x ∈ Ioc 0 T, p x = 0 → x ∈ s

lemma Separated.few (h : Separated T p q) (hp : Few T p n) : Few T q (n+1) := by
  classical
  obtain ⟨s,hs,he⟩ := hp
  let A := {x ∈ Ioc 0 T | q x = 0}
  let r := fun x => (s.filter (· < x)).card
  have hr : MapsTo r A (Finset.range (n+1) : Set ℕ) := by
    intro x _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((s.card_filter_le _).trans hs))
  have hm : StrictMonoOn r A := by
    intro x hx y hy hxy
    obtain ⟨t,ht,hh⟩ := h x y hx.1.1 hxy hy.1.2 hx.2 hy.2
    have ht' := he t ⟨hx.1.1.trans ht.1,ht.2.le.trans hy.1.2⟩ hh
    apply Finset.card_lt_card
    refine ⟨fun a ha => ?_,fun hn => ?_⟩
    · obtain ⟨ha,hax⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨ha,hax.trans hxy⟩
    exact ht.1.not_gt (Finset.mem_filter.mp (hn (Finset.mem_filter.mpr ⟨ht',ht.2⟩))).2
  have ha := Set.Finite.of_injOn hr hm.injOn (Finset.finite_toSet _)
  refine ⟨ha.toFinset,?_,fun x hx he => ha.mem_toFinset.mpr ⟨hx,he⟩⟩
  have hf : (ha.toFinset : Set ℝ) = A := by simp
  exact (Finset.card_le_card_of_injOn r (hf.symm ▸ hr) (hf.symm ▸ hm.injOn)).trans_eq
    (Finset.card_range _)

lemma Up.reweight (h : Up T p q) (hp : Continuous p) (g : ℝ → ℝ) (hg : Continuous g)
    (h₁ : ∀ x ∈ Ioc 0 T, q x = 0 → 0 < g x*p x) : Up T g q := by
  intro x hx he
  have hh := (hg.mul hp).continuousAt.eventually_const_lt (h₁ x hx he)
  obtain ⟨hl,hr⟩ := h x hx he
  constructor
  · filter_upwards [hl,hh.filter_mono nhdsWithin_le_nhds] with t h h'
    have hv := mul_neg_of_pos_of_neg h' h
    change g t*p t*(p t*q t) < 0 at hv
    have hz : g t*q t*(p t)^2 < 0 := by nlinarith only [hv]
    exact neg_of_mul_neg_left hz (sq_nonneg _)
  intro ht
  filter_upwards [hr ht,hh.filter_mono nhdsWithin_le_nhds] with t h h'
  have hv := mul_pos h' h
  change 0 < g t*p t*(p t*q t) at hv
  have hz : 0 < g t*q t*(p t)^2 := by nlinarith only [hv]
  exact pos_of_mul_pos_left hz (sq_nonneg _)

lemma Up.single (h : Up T p q) (hp : Continuous p) (hq : Continuous q)
    (ha : a ≠ 0) (h₁ : ∀ x ∈ Ioc 0 T, q x = 0 → 0 < a*p x) : Few T q 1 := by
  have hh := h.reweight hp (fun _ => a) continuous_const h₁
  exact (hh.separated (continuous_const.mul hq)).few
    (n := 0) ⟨∅,le_rfl,fun _ _ he => (ha he).elim⟩

lemma Few.closed (h : Few T p n) :
    ∃ s : Finset ℝ, s.card ≤ n+1 ∧ ∀ x ∈ Icc 0 T, p x = 0 → x ∈ s := by
  obtain ⟨s,hs,hh⟩ := h
  refine ⟨insert 0 s,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ hs),?_⟩
  intro x hx hp
  rcases hx.1.eq_or_lt with h₁|h₁
  · exact Finset.mem_insert.mpr (.inl h₁.symm)
  exact Finset.mem_insert.mpr (.inr (hh x ⟨h₁,hx.2⟩ hp))

end Crossing
end STLC3
