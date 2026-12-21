/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ExcScale
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Hinge Param Module

variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X : System m}
    {K : ℝ} {f : Family B D F i X {0} K} {Y : ℝ × Times n → State}
    {α : Type} [Fintype α] [LinearOrder α] [Nonempty α]
    {j : α ↪ Fin n} {r : Fin n} {a R : ℝ}

def common {U : Set State} (f : Family B D F i X U K) (r : Fin n) (s : ℝ) :=
  f.scale (f.theta,s) r

lemma common_pos {U : Set State} (f : Family B D F i X U K) (r : Fin n) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < f.common r s := by
  filter_upwards [(vertical f.theta).eventually f.scale_pos,self_mem_nhdsWithin] with s hs hs'
  exact hs hs' r

omit [LinearOrder α] in
lemma Lower.fixed (hl : f.Lower j r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
    ∃ G : Submodule ℝ (Vary α), finrank ℝ (Vary α) ≤ finrank ℝ G + (D+8) ∧
      ∀ v, Active (f.dur s) v → f.horizontal s v = 0 →
        c * f.common r s / longest j (f.dur s) * ‖G.starProjection (Times.select j v)‖^2 ≤
          f.form s v v := by
  obtain ⟨c,hc,h⟩ := hl
  refine ⟨c,hc,?_⟩
  filter_upwards [h,f.initial] with s hs hs'
  rw [hs'] at hs
  simp only [Vary,finrank_euclideanSpace]
  exact hs

/-- Quantitative strict estimate for distinct designated slots. The
window for Σ times the longest designated duration is independent of
the coefficients and of the particular small time. -/
theorem Normalized.strict (h : f.Normalized Y) (hl : f.Lower j r)
    (hn : D+10 < Fintype.card α) (ha : 0 < a) (hR : 0 ≤ R) (M b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ g : f.Good s,
      ∀ (P : Pairs α (Fin n)) (S : ℝ), P.Coefficients (f.toll s) R S (M * f.common r s) →
        f.Used P → f.OnLine Y s g.ready P → P.Picks j a →
        S * longest j (f.dur s) < δ →
        ∃ k, b * f.common r s * S < P.diag (f.hinge s g.ready) k := by
  obtain ⟨C,_,hu⟩ := h.upper R
  obtain ⟨c,hc,hh⟩ := hl.fixed
  obtain ⟨U,hU,ht⟩ := f.speed_bound
  obtain ⟨δ,hδ,hw⟩ := exc_window ha hc (Pairs.factor α R) U (Pairs.loss α C) M b
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hu,hh,ht,f.good,f.common_pos r] with s hs hs' ht' hg hp
  refine ⟨hg,?_⟩
  intro P S hcoef huse he hpick hS
  obtain ⟨G,hG,hlo⟩ := hs'
  have ht₀ : 0 < longest j (f.dur s) := by
    obtain ⟨k⟩ := ‹Nonempty α›
    apply lt_of_lt_of_le _ (le_longest _ _ k)
    apply (hg.live _).mp
    rcases hpick.hit k with h|h
    · rw [h]; exact (huse k).1
    · rw [h]; exact (huse k).2
  obtain ⟨hw₁,hw₂⟩ := hw (zero_le_one.trans hcoef.big) ht₀ hp hS
  have hv (k) : 0 ≤ (f.hinge s hg.ready).speed k ∧
      (f.hinge s hg.ready).speed k ≤ U * f.dur s k := (ht' k).2.2
  have hb := hpick.norm_estimate (f.standard s hg.ready) ha.le hR
    (by linarith : 0 ≤ U) hv ht₀ hcoef hw₁
  refine strict_diagonal (f.form s) (f.horizontal s) (P.combine (f.hinge s hg.ready))
    (Times.select j) G hG ?_ (by positivity) (by positivity) hw₂ hb
    (fun x => hlo _ (hg.active_pairs huse x)) (hs hg.ready P S _ hcoef huse he)
  rw [show finrank ℝ Plane = 2 by simp [Plane]]
  omega

end Hierarchy.Family
end STLC3
