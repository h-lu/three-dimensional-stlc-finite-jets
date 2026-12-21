/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TestArcs
import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Sturm

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ι → E → ℝ}

lemma simultaneous [Nontrivial E] {r : ℝ} (hr : 0 < r)
    (hf : ∀ i, AnalyticOnNhd ℝ (f i) (ball 0 r)) (s : Finset ι) :
    ∃ x ∈ ball (0:E) r, x ≠ 0 ∧ ∀ i ∈ s, (∀ᶠ z in 𝓝 0, f i z = 0) ∨ f i x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx,hx'⟩ := (Eventually.and (show ∀ᶠ x in 𝓝[≠] (0:E), x ∈ ball 0 r from
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)) eventually_mem_nhdsWithin).exists
    exact ⟨x,hx,hx',by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x,hx,hx',he⟩ := ih
    have hs : ∀ᶠ y in 𝓝 x, ∀ j ∈ s, (∀ᶠ z in 𝓝 0, f j z = 0) ∨ f j y ≠ 0 := by
      apply (eventually_all_finset _).mpr
      intro j hj
      rcases he j hj with h|h
      · exact Eventually.of_forall (fun _ => Or.inl h)
      exact ((hf j _ hx).continuousAt.eventually_ne h).mono (fun _ h => Or.inr h)
    have hb : ∀ᶠ y in 𝓝 x, y ∈ ball (0:E) r := isOpen_ball.mem_nhds hx
    have hn : ∀ᶠ y in 𝓝 x, y ≠ (0:E) := continuousAt_id.eventually_ne hx'
    by_cases hz : ∀ᶠ y in 𝓝 x, f i y = 0
    · have hall := (hf i).eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0)
        (fun _ _ => analyticAt_const) (convex_ball _ _).isPreconnected hx hz
      have h₀ : ∀ᶠ z in 𝓝 0, f i z = 0 := (eventually_mem_set.mpr
        (ball_mem_nhds (0:E) hr)).mono (fun _ h => hall h)
      exact ⟨x,hx,hx',by rw [Finset.forall_mem_insert]; exact ⟨Or.inl h₀,he⟩⟩
    have hfr : ∃ᶠ y in 𝓝 x, f i y ≠ 0 := by
      intro hh
      exact hz (hh.mono (fun y hy => not_not.mp hy))
    obtain ⟨y,hy,hyb,hyn,hys⟩ := (hfr.and_eventually (hb.and (hn.and hs))).exists
    exact ⟨y,hyb,hyn,by rw [Finset.forall_mem_insert]; exact ⟨Or.inr hy,hys⟩⟩

theorem regular_axis [Finite ι] [Nontrivial E] (hf : ∀ i, AnalyticAt ℝ (f i) 0) :
    ∃ v : E, v ≠ 0 ∧ ∀ i, (∀ᶠ z in 𝓝 0, f i z = 0) ∨ ¬∀ᶠ t in 𝓝 (0:ℝ), f i (t • v) = 0 := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_all.mpr (fun i => (hf i).eventually_analyticAt))
  obtain ⟨v,hv,hv',ha⟩ := simultaneous (f := f) hr (fun i x hx => he x hx i) Finset.univ
  refine ⟨v,hv',fun i => ?_⟩
  rcases ha i (Finset.mem_univ _) with h|h
  · exact Or.inl h
  right
  intro hz
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  have hg : AnalyticOnNhd ℝ (fun t => f i (L t)) (L ⁻¹' ball (0:E) r) :=
    fun t ht => (he _ ht i).comp (L.analyticAt t)
  have h₀ : (0:ℝ) ∈ L ⁻¹' ball (0:E) r := by simp [hr]
  have h₁ : (1:ℝ) ∈ L ⁻¹' ball (0:E) r := by simpa [L] using hv
  have h' := hg.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0)
    (fun _ _ => analyticAt_const) ((convex_ball _ _).linear_preimage L.toLinearMap).isPreconnected
    h₀ hz h₁
  exact h (by simpa [L] using h')

end Sturm
end STLC3
