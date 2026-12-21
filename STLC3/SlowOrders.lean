/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ContestReverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular Division
namespace Channel
variable {m : ℕ} {F : Frame} {X : System m} {i : Label m} (D : Channel F X i)
  {v : Input m} (hv : InCube v) {u : Input m} {t s r x z a b c e C L M : ℝ}
  {k n : ℕ} {p : Pair} {w : Space} {Q P : ℝ → State} {A B H T U Z : ℝ → ℝ}

variable {D hv} {δ : ℝ} {S : Space → ℝ}
open Position

/-- Zero tags the identically vanishing pair. A nonzero pair at a
stationary field always has strictly positive order. -/
def AxisOrder (D : Channel F X i) (v : Input m) (k : ℕ) :=
  (k = 0 ∧ ∀ᶠ x in 𝓝 (0:ℝ), D.pair v (x,0) = 0) ∨ ∃ c e, D.AxisLead v k c e

def LocalScale (k : ℕ) (A : ℝ → ℝ) :=
  k = 0 ∨ ∃ M : ℝ, 0 < M ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), |A t|^k ≤ M*t

lemma axis_order (D : Channel F X i) (hz : X.velocity v 0 = 0) :
    ∃ k, D.AxisOrder v k := by
  have ha : AnalyticAt ℝ (fun x => D.pair v (x,0)) 0 :=
    (D.pair_an v).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  by_cases h : ∀ᶠ x in 𝓝 (0:ℝ), D.pair v (x,0) = 0
  · exact ⟨0,.inl ⟨rfl,h⟩⟩
  obtain ⟨k,⟨c,e⟩,hne,hh⟩ := Leading.exists_of_nonzero ha h
  have h₀ : D.pair v (0,0) = 0 := Prod.ext (D.still_zero hz).2.1 (D.still_zero hz).2.2
  exact ⟨k,.inr ⟨c,e,hz,hh.positive_degree hne h₀,hh,hne⟩⟩

lemma nonlocal_large (ha : one.known A) (hl : ¬ LocalScale k A)
    (M : ℝ) (hm : 0 < M) : ∀ᶠ t in 𝓝[>] (0:ℝ), M*t < |A t|^k := by
  rcases one.dichotomy (one.pow (one.abs ha) k) (one.mul (one.const M) identity) with h|h
  · exact (hl (.inr ⟨M,hm,h⟩)).elim
  exact h

lemma nonlocal_limit (ha : one.known A) (hl : ¬ LocalScale k A) :
    Tendsto (fun t => t/|A t|^k) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [nonlocal_large ha hl (1/ε) (by positivity),self_mem_nhdsWithin] with t ht hp
  change 0 < t at hp
  have hx := lt_trans (by positivity) ht
  rw [Real.dist_eq,sub_zero,abs_of_pos (div_pos hp hx),div_lt_iff₀ hx,mul_comm]
  rwa [one_div,inv_mul_eq_div,div_lt_iff₀ hε] at ht

lemma Contest.directions (h : D.Contest v C A H) (hl : ¬ LocalScale k A) :
    Outer k C A H ∨ Outer k C (-A) (-H) := by
  have hh := nonlocal_limit h.known hl
  rcases one.sign h.known with he|he|he
  · exact (hl (.inr ⟨1,one_pos,by
      filter_upwards [he,self_mem_nhdsWithin] with t he ht
      simpa [he,zero_pow (show k ≠ 0 from fun h => hl (.inl h))] using le_of_lt ht⟩)).elim
  · have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < (-A) t := he.mono fun _ h => neg_pos.mpr h
    have hr := h.reverse
    exact Or.inr ⟨hr.known,tendsto_nhdsWithin_iff.mpr ⟨hr.zero,hp⟩,
      hh.congr' (he.mono fun t h => by simp only [abs_of_neg h,Pi.neg_apply]),hr.finite,hr.bound⟩
  exact Or.inl ⟨h.known,tendsto_nhdsWithin_iff.mpr ⟨h.zero,he⟩,
    hh.congr' (he.mono fun t h => by rw [abs_of_pos h]),h.finite,h.bound⟩


def FarTest (D : Channel F X i) (v : Input m) (k : ℕ) (C : ℝ) (Q : ℝ → State) :=
  ∃ T A H, Dial T ∧ D.Contest v C A H ∧ ¬ LocalScale k A ∧
    ∀ᶠ s in 𝓝[>] (0:ℝ), D.target A H (T s) = Q s

lemma AxisLead.supplies (h : D.AxisLead v k c e) (hv : InCube v) (C : ℝ) :
    ∃ S : X.Supply, ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ (a : ℝ) A H,
      D.Contest v C A H → Outer k C A H →
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ x ∈ S.sets τ, 0 < F.gain a x (D.target A H t) := by
  by_cases hg : ∃ A H, D.Contest v C A H ∧ Outer k C A H
  · obtain ⟨_,_,hc,ha⟩ := hg
    obtain ⟨S,hs⟩ := (ha.outward h hc).sources hv C
    refine ⟨S,?_⟩
    filter_upwards [hs] with τ hs a A H hg he
    exact hs a A H he hg.initial
  exact ⟨System.Supply.zero X,Eventually.of_forall fun _ _ A H hc ha =>
    (hg ⟨A,H,hc,ha⟩).elim⟩

theorem AxisOrder.excludes (h : D.AxisOrder v k) (hv : InCube v) (C : ℝ) :
    Excludes F X (D.FarTest v k C) := by
  rcases h with h|⟨c,e,h⟩
  · refine ⟨System.Supply.zero X,System.Supply.zero X.opposite,?_⟩
    filter_upwards with τ a d Q he
    obtain ⟨_,_,_,_,_,hh,_⟩ := he
    exact (hh (.inl h.1)).elim
  obtain ⟨S,hs⟩ := h.supplies hv C
  obtain ⟨_,_,hr⟩ := h.reverse
  obtain ⟨U,hu⟩ := hr.supplies hv C
  refine ⟨S,U,?_⟩
  filter_upwards [hs,hu] with τ hs hu a d Q he
  obtain ⟨T,A,H,ht,hc,hl,hq⟩ := he
  rcases hc.directions hl with h|h
  · left
    filter_upwards [ht.tends.eventually (hs a A H hc h),hq] with s hs hq
    rwa [← hq]
  right
  filter_upwards [ht.tends.eventually (hu d (-A) (-H) hc.reverse h),hq] with s hs hq
  simpa only [reversed_target,gain_flip,hq] using hs

end Channel
end MonotoneChart
end STLC3
