/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ChannelMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Division
open Tame Tame.Radius Singular
variable {f g : Pair → ℝ} {C s r : ℝ} {k n : ℕ}

/-- Strict increase relative to an exponential barrier, only in the
iterated order of the two variables. No uniform lower bound is used. -/
structure Pressure (f : Pair → ℝ) (C : ℝ) : Prop where
  analytic : AnalyticAt ℝ f 0
  zero : ∀ᶠ r in 𝓝 (0:ℝ), f (0,r) = 0
  signs : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
    f (s,r) ≤ 0 ∧ C*f (s,r) < dt f (s,r)

lemma weak_zero {F : ℝ → ℝ} (ha : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), F s ≤ 0 ∧ C*F s ≤ deriv F s) :
    ∀ᶠ s in 𝓝 (0:ℝ), F s = 0 := by
  by_contra hn
  obtain ⟨k,u,hu,h⟩ := Leading.exists_of_nonzero ha hn
  have hp := h.positive hu hz
  rcases lt_or_gt_of_ne hu with hh|hh
  · cases k with
    | zero => exact (Nat.lt_irrefl _ hp).elim
    | succ k =>
      have hm : Leading k (fun s => C*F s) 0 := by
        simpa using (Leading.of_analytic (analyticAt_const (x := (0:ℝ))
          (v := C) (𝕜 := ℝ))).smul (h.mono (Nat.lt_succ_self k))
      have hl := (hm.sub h.deriv).pos (by
        rw [smul_eq_mul]
        exact sub_pos.mpr (mul_neg_of_pos_of_neg (by positivity) hh))
      obtain ⟨s,hs,he⟩ := (hl.and he).exists
      exact (sub_pos.mp hs).not_ge he.2
  obtain ⟨s,hs,he⟩ := ((h.pos hh).and he).exists
  exact hs.not_ge he.1

lemma Pressure.axis (h : Pressure f C) : ∀ᶠ s in 𝓝 (0:ℝ), f (s,0) = 0 := by
  have ha : AnalyticAt ℝ (fun s : ℝ => (s,(0:ℝ))) 0 := analyticAt_id.prod analyticAt_const
  have ht : Tendsto (fun s : ℝ => (s,(0:ℝ))) (𝓝[>] 0) (𝓝 0) :=
    ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply weak_zero (C := C) (h.analytic.comp (f := fun s : ℝ => (s,(0:ℝ))) ha) h.zero.self_of_nhds
  filter_upwards [h.signs,ht.eventually h.analytic.eventually_analyticAt,
    ht.eventually (dt_analytic h.analytic).eventually_analyticAt] with s hs hf hd
  have hv : Tendsto (fun r => (s,r)) (𝓝[>] (0:ℝ)) (𝓝 (s,0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hh := hf.continuousAt.tendsto.comp hv
  refine ⟨le_of_tendsto hh (hs.mono fun _ h => h.1),?_⟩
  refine le_trans ?_ (dt_spec hf).deriv.symm.le
  exact le_of_tendsto_of_tendsto (hh.const_mul C) (hd.continuousAt.tendsto.comp hv)
    (hs.mono fun _ h => h.2.le)

end Division
end STLC3
