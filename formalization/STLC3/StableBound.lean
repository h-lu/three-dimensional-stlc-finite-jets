/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StableInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α : Type} {u : Ultrafilter α}
    {V E H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f g : α × V → ℝ} {p : α × V → E} {q : α × V → H}
    {a b c : α → ℝ} {A : E} {B : H} {C : ℝ}

variable {r s : α × ℝ → ℝ} {w : α × H → V}

namespace Stable

lemma bulk (h : Stable u f) : Bulk u f := Relative.bulk (a := fun i => f (i,0)) h

lemma factor (h : Stable u f) : ∃ g, Pack u g ∧ Tendsto g (box u V) (𝓝 1) ∧
    ∀ᶠ z in box u V, f z = f (z.1,0)*g z := h

lemma pack (h : Stable u f) (hb : ∀ᶠ i in u, |f (i,0)| ≤ C) : Pack u f := by
  obtain ⟨g,hg,_,he⟩ := h.factor
  exact ((pack_scalar V (a := fun i => f (i,0)) hb).mul hg).congr (EventuallyEq.symm he)

lemma normalized (h : Stable u f) (hn : ∀ᶠ i in u, f (i,0) ≠ 0) :
    Pack u (fun z => f z / f (z.1,0)) ∧
    Tendsto (fun z => f z / f (z.1,0)) (box u V) (𝓝 1) := by
  obtain ⟨g,hg,ht,he⟩ := h.factor
  have hh : g =ᶠ[box u V] fun z => f z / f (z.1,0) := by
    filter_upwards [he,tendsto_fst.eventually hn] with z hz hn
    rw [hz]
    field_simp
  exact ⟨hg.congr hh,ht.congr' hh⟩

lemma comp (h : Stable u f) (hw : Pack u w) (ht : Tendsto w (box u H) (𝓝 0))
    (h₀ : ∀ᶠ i in u, w (i,0) = 0) : Stable u (fun z => f (z.1,w z)) := by
  obtain ⟨g,hg,hl,he⟩ := h.factor
  have hs : Tendsto (fun z : α × H => (z.1,w z)) (box u H) (box u V) :=
    tendsto_fst.prodMk ht
  refine ⟨_,pack_comp hg hw ht,hl.comp hs,?_⟩
  filter_upwards [hs.eventually he,tendsto_fst.eventually h₀] with z hz h₁
  simpa only [h₁] using hz

lemma comparable (h : Stable u f) :
    ∀ᶠ z in box u V, |f (z.1,0)|/2 ≤ |f z| ∧ |f z| ≤ 2*|f (z.1,0)| := by
  obtain ⟨g,_,ht,he⟩ := h.factor
  filter_upwards [he,ht.abs.eventually (Icc_mem_nhds
    (by norm_num : (1/2:ℝ) < |1|) (by norm_num : |(1:ℝ)| < 2))] with z hz hg
  rw [hz,abs_mul,div_eq_mul_one_div,mul_comm 2]
  exact ⟨mul_le_mul_of_nonneg_left hg.1 (abs_nonneg _),
    mul_le_mul_of_nonneg_left hg.2 (abs_nonneg _)⟩

lemma positive (h : Stable u f) (hp : ∀ᶠ i in u, 0 < f (i,0)) :
    ∀ᶠ z in box u V, 0 < f z := by
  obtain ⟨g,_,ht,he⟩ := h.factor
  filter_upwards [he,ht.eventually_const_lt one_pos,tendsto_fst.eventually hp] with z hz hg hp
  exact (mul_pos hp hg).trans_eq hz.symm

lemma dot_factor (h : Stable u r) :
    ∃ g, Pack u g ∧ ∀ᶠ z in box u ℝ, dot r z = r (z.1,0)*g z := by
  obtain ⟨g,hg,_,he⟩ := h.factor
  refine ⟨_,pack_dot hg,?_⟩
  filter_upwards [pack_analytic hg,box_local he] with z hz he
  exact ((hz.differentiableAt.hasDerivAt.const_mul (r (z.1,0))).congr_of_eventuallyEq he).deriv

lemma estimate (h : Stable u r) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ z in box u ℝ, |r z|+|dot r z| ≤ L*|r (z.1,0)| := by
  obtain ⟨g,hg,he⟩ := h.dot_factor
  obtain ⟨L,hL,hb⟩ := pack_bounded hg
  refine ⟨2+L,by positivity,?_⟩
  filter_upwards [h.comparable,he,hb] with z hz he hb
  rw [he,abs_mul,add_mul,mul_comm L]
  exact add_le_add hz.2 (mul_le_mul_of_nonneg_left hb (abs_nonneg _))

end Stable
end Tame.Preparation
end STLC3
