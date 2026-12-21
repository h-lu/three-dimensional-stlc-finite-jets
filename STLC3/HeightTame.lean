/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.HeightSecant
public import STLC3.SourcePaths
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open Tame
namespace RayHeight

variable {n : ℕ} {f g u : ℝ → ℝ}

lemma root_func (hn : 0 < n) : Func (fun t : ℝ => root n |t|) := by
  intro α l K x hx
  have h := (Func.id.abs K hx).scalar
  apply K.tuple_scalar
  rcases K.dichotomy h (K.const 0) with he|he
  · refine K.congr (K.const 0) (he.mono fun a ha => ?_)
    have hz := le_antisymm (show |x a| ≤ 0 from ha) (abs_nonneg _)
    change 0 = root n |x a|
    rw [hz,root_zero hn]
  exact K.root hn h he

lemma Puiseux.tame (hf : Puiseux f) :
    ∃ g : ℝ → ℝ, Func g ∧ g 0 = 0 ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ p ∈ Icc 0 r, f p = g p := by
  obtain ⟨n,u,h⟩ := hf
  obtain ⟨v,hv,he⟩ := analytic_germ h.analytic
  have hz := he.eq_of_nhds
  refine ⟨_,hv.comp (root_func h.pos),by simp [root_zero h.pos,← hz,h.zero],?_⟩
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.repr.and
    ((root_near h.pos).eventually (he.filter_mono nhdsWithin_le_nhds)))
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr p hp
  rw [abs_of_nonneg hp.1]
  rcases hp.1.eq_or_lt with hh|hh
  · rw [← hh,root_zero h.pos,h.origin,← hz,h.zero]
  obtain ⟨h₁,h₂⟩ := hd ⟨hh,hp.2.trans_lt hr.2⟩
  exact h₁.trans h₂

lemma Puiseux.known (hf : Puiseux f) : Radius.one.known f := by
  obtain ⟨g,hg,_,he⟩ := hf.tame
  apply Radius.one.congr (hg Radius.one Radius.regular.point).scalar
  filter_upwards [he,self_mem_nhdsWithin] with r hr hr'
  exact (hr r (right_mem_Icc.mpr (le_of_lt hr'))).symm

lemma Puiseux.secants_small (hf : Puiseux f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ δ ∈ Icc (0:ℝ) 1,
      |f r - f ((1-δ)*r)| ≤ ε*δ := by
  suffices ∀ g, Puiseux g → (∀ᶠ r in 𝓝[>] (0:ℝ), 0 < g r) →
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ δ ∈ Icc (0:ℝ) 1,
        |g r - g ((1-δ)*r)| ≤ ε*δ by
    rcases (Radius.one.sign hf.known).symm with (hn|hp)|he
    · filter_upwards [this _ hf.neg (hn.mono fun _ h => neg_pos.mpr h)] with r hr δ hδ
      simpa only [neg_sub_neg,abs_sub_comm] using hr δ hδ
    · exact this _ hf hp
    · obtain ⟨η,hη,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
      filter_upwards [Ioo_mem_nhdsGT hη] with r hr δ hδ
      have hi := inner_mem hr.1 hδ
      have hi' : f ((1-δ)*r) = 0 := by
        rcases hi.1.eq_or_lt with hh|hh
        · rw [← hh,hf.zero]
        exact h ⟨hh,hi.2.trans_lt hr.2⟩
      rw [hi',show f r = 0 from h hr,sub_zero,abs_zero]
      exact mul_nonneg hε.le hδ.1
  rintro g ⟨n,u,h⟩ hp
  obtain ⟨k,hk,c,hc,hu⟩ := h.lead hp
  have hn := h.pos
  have hv : Tendsto (fun r : ℝ => 2*c*k*r^((k:ℝ)/n)) (𝓝[>] 0) (𝓝 0) := by
    have hx := (Real.continuousAt_rpow_const (0:ℝ) ((k:ℝ)/n)
      (.inr (by positivity))).tendsto
    simpa [Real.zero_rpow (by positivity : (k:ℝ)/n ≠ 0)] using
      (hx.const_mul (2*c*k)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [hv.eventually_le_const hε,h.positive_change hk hc hu,self_mem_nhdsWithin]
    with r hr hs hr' δ hδ
  obtain ⟨hl,hh⟩ := hs δ hδ
  have hδ₀ := hδ.1
  change 0 < r at hr'
  rw [abs_of_nonneg (le_trans (by positivity) hl)]
  linarith only [hh,mul_le_mul_of_nonneg_right hr hδ₀]

end RayHeight
end STLC3
