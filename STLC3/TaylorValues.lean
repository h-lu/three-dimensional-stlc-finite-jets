/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TaylorStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Taylor
open Scale Tame.Preparation
variable {A B : ℝ × ℝ → ℝ} {k : ℕ} {w : ℝ}

lemma real_grain {f : ℝ → ℝ} (ha : AnalyticAt ℝ f 0) (k : ℕ) :
    along tiny f ≲ₐ grain^k ↔ ∃ c, Leading k f c := by
  rw [← grain_order ha,mag_real,Dominated.abs_left]

lemma real_lead {f : ℝ → ℝ} (ha : AnalyticAt ℝ f 0) (h : along tiny f ≲ₐ grain^k) :
    Leading k f (term f k) := by
  obtain ⟨_,he⟩ := (real_grain ha _).mp h
  rwa [leading_term he]

lemma lower_iff {f : ℝ → ℝ} {c : ℝ} (h : Leading k f c) :
    grain^k ≲ₐ along tiny f ↔ c ≠ 0 := by
  rw [← Dominated.abs_right,← mag_real]
  refine ⟨fun hl he => ?_,mag_lower h⟩
  subst c
  obtain ⟨_,hv⟩ := h.upgrade
  exact (grain_later (Nat.lt_succ_self k)).not_ge (pow_ne_zero _ grain_pos.ne')
    (hl.trans (mag_scale hv))

lemma faint_iff {f : ℝ → ℝ} {c : ℝ} (h : Leading k f c) :
    along tiny f ≪ₐ grain^k ↔ c = 0 := by
  refine ⟨fun hs => by_contra fun hc =>
    hs.not_ge (pow_ne_zero _ grain_pos.ne') ((lower_iff h).mpr hc),?_⟩
  intro he
  exact smaller (fun hl => (lower_iff h).mp hl he)

lemma positive_iff {f : ℝ → ℝ} {c : ℝ} (h : Leading k f c)
    (hs : 0 ≤ along tiny f) :
    0 < c ↔ grain^k ≲ₐ along tiny f := by
  have ht : 0 ≤ c := by
    apply ge_of_tendsto ((h.scaled).mono_left tiny_le)
    filter_upwards [tiny_pos,along_le.mp hs] with s hp he
    exact mul_nonneg (inv_nonneg.mpr (pow_pos hp _).le) he
  rw [lower_iff h]
  exact ⟨fun x => x.ne',fun x => ht.lt_of_ne (Ne.symm x)⟩

namespace StripOrder
variable (h : StripOrder k A)
include h

lemma zero_iff (hw : w ∈ Icc (0:ℝ) 1) :
    arc A w ≪ₐ grain^k ↔ reduce A k (0,w) = 0 := faint_iff (h.lead hw)

lemma ne_iff (hw : w ∈ Icc (0:ℝ) 1) :
    grain^k ≲ₐ arc A w ↔ reduce A k (0,w) ≠ 0 := lower_iff (h.lead hw)

lemma pos_iff (hw : w ∈ Icc (0:ℝ) 1) (ha : 0 ≤ arc A w) :
    0 < reduce A k (0,w) ↔ grain^k ≲ₐ arc A w := positive_iff (h.lead hw) ha

lemma equal {v : ℝ} (hB : StripOrder k B) (hw : w ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (he : ∀ᶠ s in tiny, A (s,w) = B (s,v)) :
    reduce A k (0,w) = reduce B k (0,v) := by
  apply tendsto_nhds_unique_of_eventuallyEq ((h.limit hw).mono_left tiny_le)
    ((hB.limit hv).mono_left tiny_le)
  filter_upwards [he] with s hs
  rw [hs]

end StripOrder
end Taylor

end STLC3
