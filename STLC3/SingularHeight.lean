/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DefectRoot
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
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
variable {d N k : ℕ} {C t r u v δ : ℝ} {B : ℝ × ℝ → ℝ} {f g : ℝ → ℝ}
    {W : ℝ → Track} {p q : Track}

open Tame Tame.Radius RayHeight
variable {A : ℝ × ℝ → ℝ} {h a : ℝ → ℝ} {x y z : ℝ}

def height (f : ℝ → ℝ) (t : ℝ) := t*f t

def speed (f : ℝ → ℝ) (t : ℝ) := f t + radial f t

@[simp] lemma height_zero (f : ℝ → ℝ) : height f 0 = 0 := zero_mul _

lemma FiniteGerm.height_limit (hf : FiniteGerm f) : Tendsto (height f) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨a,ht⟩ := hf.finite
  simpa only [zero_mul] using!
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).mul ht

lemma FiniteGerm.puiseux (hf : FiniteGerm f) : Puiseux (height f) :=
  Puiseux.of_known (one.mul identity hf.known) hf.height_limit (height_zero _)

lemma FiniteGerm.velocity (hf : FiniteGerm f) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt (height f) (speed f t) t := by
  filter_upwards [regular.scalar hf.known] with t ht
  simpa only [one_mul] using! (hasDerivAt_id' t).mul ht.differentiableAt.hasDerivAt

lemma FiniteGerm.speed_finite (hf : FiniteGerm f) : FiniteGerm (Singular.speed f) :=
  hf.add hf.euler.1

lemma defect_eq (A : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (s : ℝ) :
    defect A f s = speed f s - A (s,f s) := rfl

lemma Law.chase (H : Law A) (hf : FiniteGerm f) (hg : FiniteGerm g)
    (hp : ∀ᶠ t in 𝓝[>] (0:ℝ), A (t,f t) < speed f t)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), defect A g t = 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), g t < f t ∧
      f t-g t ≤ 2*(speed f t-A (t,f t)) := by
  have hl : ∀ᶠ t in 𝓝[>] (0:ℝ), g t < f t := by
    rcases one.compare hf.known hg.known with h|h|h
    · obtain ⟨s,hs,hp,he⟩ := ((localize h).and (hp.and he)).exists
      have hh : defect A f s = defect A g s := by
        rw [defect,defect,radial,radial,hs.self_of_nhds,EventuallyEq.deriv_eq hs]
      exact (ne_of_gt (sub_pos.mpr hp) (hh.trans he)).elim
    · obtain ⟨s,hs,hp,he,h⟩ := ((H.ordered hg hf h).and (hp.and (he.and h))).exists
      rw [he,defect_eq] at hs
      linarith
    exact h
  filter_upwards [hl,he,H.ordered hf hg hl] with s hs he ho
  exact ⟨hs,by simpa only [he,sub_zero,defect_eq A f] using ho⟩


lemma local_lipschitz (ht : ContinuousWithinAt f (Ioi 0) 0)
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), HasDerivAt f (g s) s ∧ |g s| ≤ C) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ Icc 0 t, ∀ y ∈ Icc 0 t, |f x-f y| ≤ C*|x-y| := by
  obtain ⟨δ,hδ,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht'
  have hh : ContinuousOn f (Icc 0 t) := by
    intro u hu
    rcases hu.1.eq_or_lt with he|he
    · rw [← he]
      exact (continuousWithinAt_Ioi_iff_Ici.mp ht).mono Icc_subset_Ici_self
    exact (h ⟨he,hu.2.trans_lt ht'.2⟩).1.continuousAt.continuousWithinAt
  have hp (x y : ℝ) (hx : x ∈ Icc 0 t) (hy : y ∈ Icc 0 t) (hxy : x < y) :
      |f y-f x| ≤ C*|y-x| := by
    have hI : Ioo x y ⊆ Ioo 0 δ := Ioo_subset_Ioo hx.1 (hy.2.trans ht'.2.le)
    obtain ⟨s,hs,hs'⟩ := exists_hasDerivAt_eq_slope f g hxy
      (hh.mono (Icc_subset_Icc hx.1 hy.2)) (fun _ hs => (h (hI hs)).1)
    have hw := (h (hI hs)).2
    rwa [hs',abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy.ne'))] at hw
  intro x hx y hy
  rcases lt_trichotomy x y with hxy|rfl|hxy
  · rw [abs_sub_comm,abs_sub_comm x]
    exact hp x y hx hy hxy
  · simp
  exact hp y x hy hx hxy

lemma FiniteGerm.controlled (hf : FiniteGerm f)
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), |speed f s| ≤ C) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), |f t| ≤ C ∧ AbsolutelyContinuousOnInterval (height f) 0 t := by
  have ht : ContinuousWithinAt (height f) (Ioi 0) 0 := by
    rw [ContinuousWithinAt,height_zero]
    exact hf.height_limit
  filter_upwards [local_lipschitz ht (hf.velocity.and he),self_mem_nhdsWithin] with t hh hp
  change 0 < t at hp
  have hb := hh t ⟨hp.le,le_rfl⟩ 0 ⟨le_rfl,hp.le⟩
  rw [height_zero,sub_zero,sub_zero,height,abs_mul,abs_of_pos hp,mul_comm C] at hb
  have hu := le_of_mul_le_mul_left hb hp
  refine ⟨hu,LipschitzOnWith.absolutelyContinuousOnInterval
    (K := ⟨C,(abs_nonneg _).trans hu⟩) (LipschitzOnWith.of_dist_le_mul ?_)⟩
  rw [uIcc_of_le hp.le]
  exact fun x hx y hy => by rw [Real.dist_eq,Real.dist_eq]; exact hh x hx y hy

theorem Law.solve (H : Law A) (hb : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x, |A (s,x)| ≤ C) :
    ∃ f, FiniteGerm f ∧ Puiseux (height f) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), defect A f t = 0 ∧ |f t| ≤ C ∧
        HasDerivAt (height f) (A (t,f t)) t ∧ AbsolutelyContinuousOnInterval (height f) 0 t := by
  obtain ⟨f,hf,he⟩ := H.exists_root
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), speed f t = A (t,f t) :=
    he.mono fun _ h => sub_eq_zero.mp h
  have hc := hf.controlled (C := C) ((hs.and hb).mono fun s h => by rw [h.1]; exact h.2 _)
  refine ⟨f,hf,hf.puiseux,?_⟩
  filter_upwards [hc,hf.velocity,he,hs] with t hc hd ht hs
  exact ⟨ht,hc.1,hs ▸ hd,hc.2⟩

end Singular
end STLC3
