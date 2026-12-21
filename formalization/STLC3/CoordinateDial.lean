/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DualChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular
variable {m : ℕ} {X : System m} {i j : Label m} {x y p q : State}
  {a t r z b d u v C M D : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B H h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {A Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {T U φ : ℝ → ℝ}

structure Dial (T : ℝ → ℝ) : Prop where
  analytic : AnalyticAt ℝ T 0
  zero : T 0 = 0
  positive : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < T s

lemma Dial.tends (h : Dial T) : Tendsto T (𝓝[>] 0) (𝓝[>] 0) := by
  have he := h.analytic.continuousAt.tendsto
  rw [h.zero] at he
  exact tendsto_nhdsWithin_iff.mpr ⟨he.mono_left nhdsWithin_le_nhds,h.positive⟩

lemma Dial.radial_pos (h : Dial T) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < radial T s := by
  obtain ⟨k,c,hc,hk⟩ := Param.positive_lead h.analytic h.positive
  have h₀ := hk.positive_degree hc.ne' h.zero
  exact (hk.euler h₀).pos (by rw [smul_eq_mul]; positivity)

lemma Dial.of_radial (ha : AnalyticAt ℝ T 0) (hz : T 0 = 0)
    (hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < radial T s) : Dial T := by
  have hv := nonneg_of_radial ha hz (hp.mono fun _ h => h.le)
  refine ⟨ha,hz,?_⟩
  filter_upwards [right_open hv,hp] with s hs ht
  refine lt_of_le_of_ne hs.self_of_nhds ?_
  intro he
  have hl : IsLocalMin T s := hs.mono fun _ h => he.symm.trans_le h
  simp [radial,hl.deriv_eq_zero] at ht

structure Reindex (T φ : ℝ → ℝ) : Prop where
  known : one.known φ
  near : Tendsto φ (𝓝[>] 0) (𝓝[>] 0)
  hit : ∀ᶠ t in 𝓝[>] (0:ℝ), T (φ t) = t
  back : ∀ᶠ s in 𝓝[>] (0:ℝ), φ (T s) = s

theorem Dial.reindex (h : Dial T) : ∃ φ, Reindex T φ := by
  obtain ⟨n,hn,g,hg,hg₀,hg',he⟩ := Param.straighten h.analytic h.zero h.positive
  let φ := g ∘ root n
  have ht : Tendsto φ (𝓝[>] 0) (𝓝[>] 0) := hg'.comp (root_near hn)
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), T (φ t) = t := by
    filter_upwards [((root_near hn).mono_right nhdsWithin_le_nhds).eventually he,
      self_mem_nhdsWithin] with t ht hp
    exact ht.trans (root_pow hn (le_of_lt hp))
  refine ⟨φ,(one.tuple_scalar (root_known hn)).call ((root_near hn).mono_right
    nhdsWithin_le_nhds) hg,ht,hh,?_⟩
  obtain ⟨k,c,hc,hk⟩ := Param.positive_lead h.analytic h.positive
  obtain ⟨r,hr,hm⟩ := (eventually_mem_set.mpr self_mem_nhdsWithin |>.and
    (hk.increasing (hk.positive_degree hc.ne' h.zero) hc)).exists
  have hm' := eventually_mem_set.mpr (Ioo_mem_nhdsGT (show 0 < r from hr))
  filter_upwards [hm',(ht.comp h.tends).eventually hm',h.tends.eventually hh] with s hs ht he
  exact hm.injOn (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs) he

lemma Reindex.pull (h : Reindex T φ) (ha : AnalyticAt ℝ A 0) : one.known (A ∘ φ) :=
  (one.tuple_scalar h.known).call (h.near.mono_right nhdsWithin_le_nhds) ha

end MonotoneChart
end STLC3
