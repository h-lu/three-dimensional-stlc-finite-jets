/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WordHinge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} {g : ℝ → ℝ}

/-- Euler derivative at the small positive parameter s. -/
def radial (f : ℝ → V) (s : ℝ) := s • deriv f s

lemma radial_analytic [CompleteSpace V] {f : ℝ → V} (h : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (radial f) 0 := analyticAt_id.fun_smul h.deriv

lemma radial_zero (f : ℝ → V) : radial f 0 = 0 := zero_smul _ _

lemma radial_component {u : ℝ → Times n} {s : ℝ} (hu : DifferentiableAt ℝ u s) (j : Fin n) :
    radial u s j = radial (fun r => u r j) s := by
  let π : Times n →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have h := (π.hasFDerivAt.comp_hasDerivAt s hu.hasDerivAt).deriv
  change s * π (deriv u s) = s * deriv (π ∘ u) s
  rw [h]

lemma right_open {P : ℝ → Prop} (h : ∀ᶠ s in 𝓝[>] (0:ℝ), P s) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝 s, P r := by
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h.eventually_nhds.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s hs hs'
  filter_upwards [hs,isOpen_Ioi.mem_nhds hs'] with r hr hr'
  exact hr hr'

lemma radial_null {f : ℝ → V} (h : ∀ᶠ s in 𝓝[>] (0:ℝ), f s = 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), radial f s = 0 := by
  filter_upwards [right_open h] with s hs
  have he : f =ᶠ[𝓝 s] fun _ => 0 := hs
  simp [radial,he.deriv_eq]

lemma radial_ratio (h : AnalyticAt ℝ g 0) (h₀ : g 0 = 0)
    (hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < g s) :
    ∃ k : ℕ, 0 < k ∧ Tendsto (fun s => radial g s / g s) (𝓝[>] (0:ℝ)) (𝓝 (k:ℝ)) := by
  obtain ⟨k,v,hv,hk⟩ := Leading.exists_of_nonzero h (by
    intro he
    obtain ⟨_,hs,hs'⟩ := (hp.and (he.filter_mono nhdsWithin_le_nhds)).exists
    exact hs.ne' hs')
  cases k with
  | zero =>
    obtain ⟨u,_,rfl,he⟩ := hk
    exact (hv (by simpa [h₀] using he.self_of_nhds.symm)).elim
  | succ k =>
    refine ⟨k+1,Nat.succ_pos _,?_⟩
    have hh := hk.deriv.scaled.div hk.scaled hv
    rw [smul_eq_mul,mul_div_cancel_right₀ _ hv] at hh
    rw [Nat.cast_succ]
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin,hp] with s hs hu
    change 0 < s at hs
    simp only [radial,Pi.div_apply,smul_eq_mul,pow_succ]
    field_simp

/-- Applies also to a slot whose entire germ is zero. -/
lemma radial_bounds (h : AnalyticAt ℝ g 0) (h₀ : g 0 = 0)
    (hp : (∀ᶠ s in 𝓝[>] (0:ℝ), g s = 0) ∨ ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < g s) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      0 ≤ g s ∧ g s / 2 ≤ radial g s ∧ radial g s ≤ C * g s := by
  rcases hp with hz|hp
  · refine ⟨1,le_rfl,?_⟩
    filter_upwards [hz,radial_null hz] with s h₁ h₂
    simp [h₁,h₂]
  obtain ⟨k,hk,ht⟩ := radial_ratio h h₀ hp
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨k+1,by linarith,?_⟩
  filter_upwards [hp,ht.eventually_const_le (show (1:ℝ)/2 < k by linarith),
    ht.eventually_le_const (show (k:ℝ) < k+1 by linarith)] with s hs hl hu
  refine ⟨hs.le,?_,(div_le_iff₀ hs).mp hu⟩
  linarith [(le_div_iff₀ hs).mp hl]


lemma radial_bounds_all {u : ℝ → Times n} (h : AnalyticAt ℝ u 0) (h₀ : u 0 = 0)
    (hp : ∀ j, (∀ᶠ s in 𝓝[>] (0:ℝ), u s j = 0) ∨ ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < u s j) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∀ j, 0 ≤ u s j ∧ u s j ≤ 2 * radial u s j ∧ 0 ≤ radial u s j ∧
        radial u s j ≤ C * u s j := by
  choose c hc hb using fun j => radial_bounds (Hierarchy.component h j) (by simp [h₀]) (hp j)
  let C := 2 + ∑ j, c j
  have hc₀ j := (show (0:ℝ) ≤ c j by linarith [hc j])
  refine ⟨C,le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hc₀ j),?_⟩
  filter_upwards [eventually_all.mpr hb,h.eventually_analyticAt.filter_mono nhdsWithin_le_nhds]
    with s hs ha
  intro j
  obtain ⟨hj,hl,hu⟩ := hs j
  have hc' : c j ≤ C :=
    (Finset.single_le_sum (f := c) (fun k _ => hc₀ k) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left (by norm_num))
  rw [radial_component ha.differentiableAt]
  exact ⟨hj,by linarith,by linarith,hu.trans (mul_le_mul_of_nonneg_right hc' hj)⟩

end STLC3
