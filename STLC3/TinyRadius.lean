/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RateChains
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
open Radius

/-- There is a single positive integer n for which all radii in
(0, ε^n] work for every sufficiently small ε. -/
def Tiny (P : ℝ → ℝ → Prop) :=
  ∃ n : ℕ, 0 < n ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p ∈ Ioc 0 (ε^n), P ε p

namespace Tiny
variable {P Q : ℝ → ℝ → Prop}

lemma and (h : Tiny P) (g : Tiny Q) : Tiny (fun ε p => P ε p ∧ Q ε p) := by
  obtain ⟨n,hn,he⟩ := h
  obtain ⟨m,hm,hg⟩ := g
  refine ⟨max n m,lt_max_of_lt_left hn,?_⟩
  filter_upwards [he,hg,Ioo_mem_nhdsGT one_pos] with ε h₁ h₂ hε p hp
  exact ⟨h₁ p ⟨hp.1,hp.2.trans (pow_le_pow_of_le_one hε.1.le hε.2.le (le_max_left _ _))⟩,
    h₂ p ⟨hp.1,hp.2.trans (pow_le_pow_of_le_one hε.1.le hε.2.le (le_max_right _ _))⟩⟩

lemma mono (h : Tiny P) (he : ∀ ε p, 0 < ε → 0 < p → P ε p → Q ε p) : Tiny Q := by
  obtain ⟨n,hn,h⟩ := h
  refine ⟨n,hn,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with ε hh ht p hp
  exact he _ _ ht hp.1 (hh p hp)

lemma interval (h : Tiny P) : Tiny (fun ε p => ∀ x ∈ Icc p (4*p), P ε x) := by
  obtain ⟨n,_,h⟩ := h
  refine ⟨n+1,Nat.succ_pos _,?_⟩
  filter_upwards [h,Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/4)] with ε hh hε p hp x hx
  have hu : 4*ε ≤ 1 := by linarith [hε.2]
  have he := mul_le_mul_of_nonneg_left hu (pow_nonneg hε.1.le n)
  have hv := hp.2
  rw [pow_succ] at hv
  exact hh x ⟨hp.1.trans_le hx.1,by linarith only [he,hv,hx.2]⟩

lemma eventually {P : ℝ → Prop} (h : ∀ᶠ p in 𝓝[>] (0:ℝ), P p) : Tiny (fun _ p => P p) := by
  obtain ⟨δ,hδ,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  refine ⟨1,one_pos,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε p hp
  exact he ⟨hp.1,hp.2.trans_lt (by simpa using hε.2)⟩

lemma limit {f : ℝ → ℝ} (hf : one.known f) (ht : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    Tiny (fun ε p => |f p| ≤ ε) := by
  obtain ⟨d,hd,u,hu,hz,he⟩ := root_analytic hf ht
  obtain ⟨C,hc,hh⟩ := linear_at_zero hu hz
  obtain ⟨r,hr,hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (he.and (hh.filter_mono nhdsWithin_le_nhds))
  refine ⟨2*d,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr,Ioo_mem_nhdsGT (inv_pos.mpr hc),
    Ioo_mem_nhdsGT one_pos] with ε h₁ h₂ hε p hp
  have hle : RayHeight.root d p ≤ ε^2 := by
    rw [pow_mul] at hp
    rw [← RayHeight.pow_root hd (pow_nonneg hε.1.le 2)]
    exact Real.rpow_le_rpow hp.1.le hp.2 (by positivity)
  obtain ⟨he',hh'⟩ := hr' ⟨RayHeight.root_pos d hp.1,hle.trans_lt
    ((pow_le_of_le_one hε.1.le hε.2.le (by decide : 2 ≠ 0)).trans_lt h₁.2)⟩
  rw [RayHeight.root_pow hd hp.1.le] at he'
  rw [he']
  rw [Real.norm_of_nonneg (RayHeight.root_pos d hp.1).le] at hh'
  refine hh'.trans ((mul_le_mul_of_nonneg_left hle hc.le).trans ?_)
  rw [pow_two,← mul_assoc]
  exact mul_le_of_le_one_left hε.1.le (by
    exact (mul_le_mul_of_nonneg_left h₂.2.le hc.le).trans (mul_inv_cancel₀ hc.ne').le)

end Tiny
end Tame
end STLC3
