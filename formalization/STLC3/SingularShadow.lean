/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SingularEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Singular
open Average



variable {d N k : ℕ} {C t r u v : ℝ} {B : ℝ × ℝ → ℝ} {f g : ℝ → ℝ}

variable {δ : ℝ} {W : ℝ → Track}

lemma Accurate.compare (hd : 0 < d) (hδ : 0 < δ) (hC : 0 ≤ C) (hN : C+1 ≤ N)
    (hl : Lip B δ C) (hb : B 0 = 0) (hw : Solution B d N W)
    (hf : Accurate B d N k f) (x : UnitTime) (hx : x.val = 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), |f t-W t x| ≤ t^k := by
  obtain ⟨hf₀,ht,he⟩ := hf
  have hW := hw.analytic.continuousAt.tendsto.norm
  rw [hw.zero,norm_zero] at hW
  have h := ht.abs
  rw [abs_zero] at h
  obtain ⟨r,hr,hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((h.eventually_le_const hδ).and he)
  filter_upwards [Ioo_mem_nhdsGT hδ,Ioo_mem_nhdsGT hr,
    (hW.eventually_le_const hδ).filter_mono nhdsWithin_le_nhds,
    hw.solves.filter_mono nhdsWithin_le_nhds] with t hδ hr hW hw
  apply hw.compare hd hC hN hl hb ⟨hδ.1,hδ.2.le⟩ hW _ hf₀ _ x hx
  · intro s hs
    rcases hs.1.eq_or_lt with rfl|hpos
    · have h₀ : ContinuousWithinAt f (Ioi 0) 0 := by rw [ContinuousWithinAt,hf₀]; exact ht
      exact (continuousWithinAt_Ioi_iff_Ici.mp h₀).mono Icc_subset_Ici_self
    exact (hr' ⟨hpos,hs.2.trans_lt hr.2⟩).2.1.continuousAt.continuousWithinAt
  intro s hs
  obtain ⟨h,h',h''⟩ := hr' ⟨hs.1,hs.2.trans_lt hr.2⟩
  exact ⟨h,h',h''.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2 k)
    (Nat.cast_nonneg _))⟩

/-- One convergent germ shadows every approximate solution, to the
precision of its own residual. -/
theorem shadow (ha : AnalyticAt ℝ B 0) (hb : B 0 = 0) (hd : 0 < d)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hN : C+1 ≤ N) (hl : Lip B δ C) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      ∀ k f, Accurate B d N k f →
        ∀ᶠ t in 𝓝[>] (0:ℝ), |f t-g t| ≤ t^k := by
  have hh : ∀ᶠ z in 𝓝 (0:ℝ), |B (0,z)| ≤ C*|z| := by
    filter_upwards [closedBall_mem_nhds 0 hδ] with z hz
    rw [mem_closedBall,Real.dist_eq,sub_zero] at hz
    simpa [← Prod.zero_eq_mk,hb] using hl 0 (left_mem_Icc.mpr hδ.le) z hz 0 (by simpa using hδ.le)
  obtain ⟨W,hW⟩ := solve ha hb hd hC (by linarith : C < N) hh
  let x : UnitTime := ⟨1,right_mem_Icc.mpr zero_le_one⟩
  refine ⟨fun t => W t x,((ContinuousMap.evalCLM ℝ (M := ℝ) x).analyticAt _).comp hW.analytic,
    by simp [hW.zero],?_⟩
  exact fun _ _ hf => hf.compare hd hδ hC hN hl hb hW x rfl

end Singular
end STLC3
