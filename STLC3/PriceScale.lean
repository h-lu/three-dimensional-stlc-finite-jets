/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LayerPrice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Times
open Hierarchy Positions

variable {m n : ℕ} {X : System m} {F : Frame} {b : ℝ≥0}
    {i : Fin n → Label m} {j : Label m} {p r t : Times n} {Q : Set State}
    {q : State} {L : Plane →L[ℝ] ℝ} {l l' K ε η c : ℝ}

theorem Trial.change (h : Trial F i X j l p q L t η) (hl : l' ∈ Ioo 0 ε)
    (he : ∀ k, l * p k = l' * r k) (hr : ∀ k, 0 < r k) (hη : η ≤ ε) :
    Trial F i X j l' r q L t ε := by
  refine ⟨hl,h.time.trans_le hη,h.source.trans_le hη,
    ⟨h.critical.pos,h.critical.analytic,?_,h.critical.second⟩,?_,?_⟩
  · intro v hv
    have hc : l * charge p v = l' * charge r v := by
      simp only [charge,Finset.mul_sum,← mul_assoc,he]
    rw [← hc]
    exact h.critical.first v hv
  · intro k
    rw [← he]
    exact h.marginal k
  intro k
  have ht := h.terminal k
  rw [he] at ht
  exact ht.trans_le (mul_le_mul_of_nonneg_right hη
    (pos_of_mul_pos_right ((mul_pos hl.1 (hr k)).trans ht) (h.price.1.trans h.price.2).le).le)

theorem Possible.rescale (h : Possible F i X j b Q (fun k => p k / c))
    (hc : 0 < c) (hp : ∀ k, 0 < p k) : Possible F i X j b Q p := by
  intro ε hε
  obtain ⟨l,q,L,t,hq,hL,ht⟩ := h (min ε (ε*c)) (lt_min hε (mul_pos hε hc))
  have he := lt_min_iff.mp ht.price.2
  exact ⟨l/c,q,L,t,hq,hL,ht.change ⟨div_pos ht.price.1 hc,(div_lt_iff₀ hc).mpr he.2⟩
    (fun k => by field_simp) hp (min_le_left _ _)⟩

theorem Possible.normalized (h : ∀ p : Times n, (∀ k, 1 ≤ p k) → ∃ j, Possible F i X j b Q p)
    (p : Times n) (hp : ∀ k, 0 < p k) : ∃ j, Possible F i X j b Q p := by
  have he : ∀ᶠ c in 𝓝 (0:ℝ), ∀ k, c ≤ p k :=
    eventually_all.mpr (fun k => ge_mem_nhds (hp k))
  obtain ⟨c,hc,hc'⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ c in 𝓝[>] (0:ℝ), 0 < c from self_mem_nhdsWithin)).exists
  obtain ⟨j,hj⟩ := h (fun k => p k / c) (fun k => (one_le_div hc').mpr (hc k))
  exact ⟨j,hj.rescale hc' hp⟩

def AllPrices (F : Frame) (i : Fin n → Label m) (X : System m) (b : ℝ≥0) (Q : Set State) :=
  ∀ p : Times n, (∀ k, 0 < p k) → ∃ j, Possible F i X j b Q p

theorem all_prices_origin (ho : F.Oriented X) (hX : X.drift 0 = 0)
    (hf : ¬ X.PowerBall) (hst : X.STLC) (hb : 0 < b) (i : Fin n → Label m) :
    AllPrices F i X b {0} ∨ AllPrices F.flip i X.opposite b {0} := by
  by_cases hp : ∀ p : Times n, (∀ k, 1 ≤ p k) → ∃ j, Possible F i X j b {0} p
  · exact Or.inl (Possible.normalized hp)
  push Not at hp
  obtain ⟨p,hp,hp'⟩ := hp
  refine Or.inr (Possible.normalized fun r hr => ?_)
  exact (possible_origin ho hX hf hst hb i hp hr).resolve_left (not_exists.mpr hp')

lemma trial_factors (X : System m) (hK : 1 ≤ K) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∀ {i : Fin n → Label m} {a p q L t l},
      Factors K p → Trial F i X a l p q L t ε →
        Tested (plan i p t) X (F.normal L) q l K := by
  obtain ⟨δ,hδ⟩ := System.chart_exists X.region
  have hs := (show ContinuousAt (fun ε : ℝ => ε + X.region.M*ε) 0 by
    fun_prop).tendsto.eventually_le_const (by simpa using hδ.pos)
  filter_upwards [hs,ge_mem_nhds (zero_lt_one' ℝ)] with ε he hε i a p q L t l hp h
  have hf := h.inside hδ he
  have hh := paired h.critical h.marginal hf.toFits
  have h₁ : ∀ r, 0 ≤ p r := fun r => (hp.1 r).le
  have h₂ : ∀ b ∈ (plan i p t).layout, 0 ≤ b.2 := by
    rw [Times.layout]
    intro b hb
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hb
    exact h₁ k
  exact ⟨⟨δ,hf⟩,hh,h.price.1,hp.spread _ _,hh.efficient hf h.price.1
    (hp.spread _ _) hK h₂,hh.uncovered hf (mem_alphabet a) (h.beats hε h₁)⟩

end Times
end STLC3
