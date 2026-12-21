/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SecantTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Radius
variable {P : (E × ℝ) × ℝ → Prop}

lemma separate_limit {f : ℝ → ℝ} (hf : one.known f) (a : ℝ)
    (ht : ¬ Tendsto f (𝓝[>] 0) (𝓝 a)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), η ≤ |f r-a| := by
  by_contra! hh
  apply ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h := one.dichotomy (one.const ε) (one.abs (one.sub hf (one.const a)))
  simp_rw [Real.dist_eq]
  exact h.resolve_left (fun he => by
    obtain ⟨r,hr,h'⟩ := ((hh ε hε).and_eventually he).exists
    exact hr.not_ge h')

theorem Rel.boundary_speed (hp : Rel P) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ x a, ∃ η : ℝ, 0 < η ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z ∈ frontier {u | P ((x,r),u)},
        |z-a| ≤ r^(δ:ℝ) ∨ η ≤ |z-a| := by
  obtain ⟨n,f,hf,he⟩ := hp.boundary_list
  choose d hd hh using fun i => convergence (hf i)
  obtain ⟨δ,hδ₀,hδ⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℚ)) (a := 0)).and
    (eventually_all.mpr (fun i => eventually_mem_set.mpr (Ioo_mem_nhdsGT (hd i))))).exists
  refine ⟨δ,hδ₀,?_⟩
  intro x a
  have hv (i : Fin n) : ∃ η : ℝ, 0 < η ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      |f i (x,r)-a| ≤ r^(δ:ℝ) ∨ η ≤ |f i (x,r)-a| := by
    by_cases ht : Tendsto (fun r => f i (x,r)) (𝓝[>] 0) (𝓝 a)
    · refine ⟨1,one_pos,?_⟩
      filter_upwards [hh i x a ht,Ioo_mem_nhdsGT one_pos] with r hr hr'
      exact Or.inl (hr.trans (Real.rpow_le_rpow_of_exponent_ge hr'.1 hr'.2.le
        (Rat.cast_mono (hδ i).2.le)))
    obtain ⟨η,hη,he⟩ := separate_limit (known_fibre (hf i) x) _ ht
    exact ⟨η,hη,he.mono fun _ hx => Or.inr hx⟩
  choose η hη hη' using hv
  obtain ⟨c,hc,hc'⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).and
    (eventually_all.mpr (fun i => eventually_mem_set.mpr (Ioo_mem_nhdsGT (hη i))))).exists
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_all.mpr hη'] with r hr z hz
  obtain ⟨i,rfl⟩ := he _ z hz
  exact (hr i).imp_right ((hc' i).2.le.trans)


theorem Rel.moving (hp : Rel P) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ x, (∀ t, ∀ᶠ r in 𝓝[>] (0:ℝ), ¬P ((x,r),t)) →
      ∀ d : ℝ → ℝ, ∀ a : ℝ, Tendsto d (𝓝[>] 0) (𝓝 a) →
      (∀ᶠ r in 𝓝[>] (0:ℝ), P ((x,r),d r)) →
      ∀ᶠ r in 𝓝[>] (0:ℝ), |d r-a| ≤ r^(δ:ℝ) := by
  obtain ⟨δ,hδ,hh⟩ := hp.boundary_speed
  refine ⟨δ,hδ,?_⟩
  intro x hx d a hd he
  obtain ⟨η,hη,hb⟩ := hh x a
  have ht := hd.eventually (Ioo_mem_nhds (show a-η/2 < a by linarith) (show a < a+η/2 by linarith))
  filter_upwards [he,hb,ht,hx (a+η/2),hx (a-η/2),self_mem_nhdsWithin] with r hr hb ht hu hl hpos
  have hp₀ := Real.rpow_pos_of_pos hpos (δ:ℝ)
  apply abs_le.mpr
  constructor
  · by_contra! h
    let I := Icc (a-η/2) (d r)
    have hn (z : ℝ) (hz : z ∈ I) : z ∉ frontier {u | P ((x,r),u)} := by
      intro hf
      have he : z-a < 0 := by linarith only [h,hp₀,hz.2]
      have hh := hb z hf
      rw [abs_of_neg he] at hh
      rcases hh with h₁|h₁ <;> linarith only [hz.1,hz.2,h,h₁,hη]
    exact hl ((System.Study.ContactSequence.constant_on_interval isPreconnected_Icc hn
      _ (right_mem_Icc.mpr ht.1.le) _ (left_mem_Icc.mpr ht.1.le)).mp hr)
  by_contra! h
  let I := Icc (d r) (a+η/2)
  have hn (z : ℝ) (hz : z ∈ I) : z ∉ frontier {u | P ((x,r),u)} := by
    intro hf
    have hh := hb z hf
    rw [abs_of_pos (by linarith only [h,hp₀,hz.1] : 0 < z-a)] at hh
    rcases hh with h₁|h₁ <;> linarith only [hz.1,hz.2,h,h₁,hη]
  exact hu ((System.Study.ContactSequence.constant_on_interval isPreconnected_Icc hn
    _ (left_mem_Icc.mpr ht.2.le) _ (right_mem_Icc.mpr ht.2.le)).mp hr)

end Tame
end STLC3
