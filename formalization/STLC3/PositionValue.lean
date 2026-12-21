/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PositionDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Position
open Tame Tame.Radius Singular RayHeight
variable {l u a b x y z t v w C M : ℝ} {f g h : ℝ → ℝ}

variable {k : Kernel} {L U A H B : ℝ → ℝ} {χ : ℝ × ℝ → ℝ}

def value (k : Kernel) (t : ℝ) (f : ℝ → ℝ) (v : ℝ) := row k t v (f v)

lemma local_bound (hd : HasDerivAt f y x)
    (hb : ∀ᶠ z in 𝓝 x, |f z-f x| ≤ |z-x|/10) : |y| ≤ 1/10 := by
  have ht : Tendsto (fun s => x+s) (𝓝[≠] (0:ℝ)) (𝓝 x) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := {(0:ℝ)}ᶜ))).const_add x
  apply le_of_tendsto hd.tendsto_slope_zero.abs
  filter_upwards [ht.eventually hb,self_mem_nhdsWithin] with r hr hp
  have hn : r ≠ 0 := hp
  rw [add_sub_cancel_left] at hr
  rw [smul_eq_mul,abs_mul,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr hn)]
  exact hr.trans_eq (by ring)

lemma Range.critical_bound (R : Range k t l u C M) (hv : v ∈ Icc (-C) C)
    (hf : DifferentiableAt ℝ f v) (hg : DifferentiableAt ℝ (value k t f) v)
    (hm : ∀ᶠ z in 𝓝 v, z ∈ Icc (-C) C ∧ f z ∈ Icc l u)
    (he : deriv (row k t v) (f v) = 0) :
    |deriv (value k t f) v| ≤ 1/10 := by
  have hd := ((R.regular v hv).diff _ hm.self_of_nhds.2).hasDerivAt.comp v hf.hasDerivAt
  rw [he,zero_mul] at hd
  have hi := hg.hasDerivAt.sub hd
  rw [sub_zero] at hi
  apply local_bound hi
  filter_upwards [hm] with z hz
  simp only [Pi.sub_apply,Function.comp_apply,value,sub_self,sub_zero]
  exact R.lip _ hz.1 _ hv _ hz.2

lemma Range.value_continuous (R : Range k t l u C M)
    (hs : Icc a b ⊆ Icc (-C) C) (hm : ∀ z ∈ Icc a b, f z ∈ Icc l u)
    (hf : ContinuousOn f (Icc a b)) : ContinuousOn (value k t f) (Icc a b) := by
  intro v hv
  have hd := ((R.regular v (hs hv)).diff (f v) (hm _ hv)).continuousAt.tendsto.comp
    (hf v hv : Tendsto f (𝓝[Icc a b] v) (𝓝 (f v)))
  have ht := ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := v)
    (s := Icc a b))).sub_const v).abs.div_const 10
  rw [sub_self,abs_zero,zero_div] at ht
  have hu : Tendsto (fun z => value k t f z - row k t v (f z)) (𝓝[Icc a b] v) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Real.norm_eq_abs]
    exact R.lip _ (hs hz) _ (hs hv) _ (hm _ hz)
  simpa [ContinuousWithinAt,Function.comp_def,value] using! hu.add hd

lemma uniform_lip (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x ∧ |deriv f x| ≤ 1/10)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : |f x-f y| ≤ |x-y|/10 := by
  have h (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : y < x) :
      |f x-f y| ≤ |x-y|/10 := by
    have hs : Ioo y x ⊆ Ioo a b := Ioo_subset_Ioo hy.1 hx.2
    obtain ⟨r,hr,hh⟩ := exists_deriv_eq_slope f hxy
      (hf.mono (Icc_subset_Icc hy.1 hx.2)) (fun _ he => (hd _ (hs he)).1.differentiableWithinAt)
    have hu := (hd _ (hs hr)).2
    rw [hh,abs_div,div_le_iff₀ (abs_pos.mpr (sub_pos.mpr hxy).ne')] at hu
    exact hu.trans_eq (by ring)
  rcases lt_trichotomy x y with hxy|rfl|hxy
  · rw [abs_sub_comm,abs_sub_comm x]
    exact h _ _ hy hx hxy
  · simp
  exact h _ _ hx hy hxy

end Position
end STLC3
