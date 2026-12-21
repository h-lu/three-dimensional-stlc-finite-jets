/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Possible

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Times
open Param

abbrev Values (n : ℕ) := ℝ × State × (Plane →L[ℝ] ℝ) × Times n

variable {m n : ℕ} {X : System m} {F : Frame} {b : ℝ≥0}
    {i : Fin n → Label m} {j : Label m} {ρ : Times n} {Q : Set State}

def Test (F : Frame) (i : Fin n → Label m) (X : System m) (j : Label m) (Q : Set State)
    (z : Data (Times n) (Values n)) :=
  z.1.2.2.1 ∈ Q ∧ Trial F i X j z.1.2.1 z.1.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2 z.2

lemma test_finite (hq : FiniteTest (fun x => x ∈ Q)) (ρ : Times n) (L : Plane →L[ℝ] ℝ) :
    FiniteAt (Test F i X j Q) ((ρ,(0,0,L,0)),0) := by
  let w := fun z : Data (Times n) (Values n) => z + ((ρ,(0,0,L,0)),(0:ℝ))
  have ha : AnalyticAt ℝ w 0 := analyticAt_id.fun_add analyticAt_const
  have ha₁ := (analytic_fst _).comp ha
  have ha₂ := (analytic_snd _).comp ha₁
  have ha₃ := (analytic_snd _).comp ha₂
  have ha₄ := (analytic_snd _).comp ha₃
  have hz := (analytic_fst _).comp ha₃
  exact (hq.pull hz (by simp [w])).and
    (trial_test hz ((analytic_fst _).comp ha₄) ((analytic_fst _).comp ha₂)
      ((analytic_fst _).comp ha₁) ((analytic_snd _).comp ha₄) ((analytic_snd _).comp ha)
      (by simp) (by simp))

lemma Possible.limit (h : Possible F i X j b Q ρ) :
    ∃ L : Plane →L[ℝ] ℝ, ∃ᶠ z in fibre ρ ((0,0,L,0) : Values n), Test F i X j Q z := by
  unfold Possible at h
  choose! l a g t he using h
  let u := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hu : (u : Filter ℝ) ≤ 𝓝[>] (0:ℝ) := Ultrafilter.of_le _
  have hp : ∀ᶠ ε in u, (0:ℝ) < ε := hu self_mem_nhdsWithin
  have hm : closedBall 0 (b:ℝ) ∈ (u.map g : Filter (Plane →L[ℝ] ℝ)) := by
    rw [Ultrafilter.coe_map,mem_map]
    exact hp.mono (fun ε hε => by simpa using (he ε hε).2.1)
  obtain ⟨L,_,hL⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hm
  rw [Ultrafilter.coe_map] at hL
  have hi : Tendsto id u (𝓝 (0:ℝ)) := hu.trans nhdsWithin_le_nhds
  have hl : Tendsto l u (𝓝 (0:ℝ)) := squeeze_zero'
    (hp.mono (fun ε hε => (he ε hε).2.2.price.1.le))
    (hp.mono (fun ε hε => (he ε hε).2.2.price.2.le)) hi
  have ha : Tendsto a u (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hp.mono (fun ε hε => (he ε hε).2.2.source.le)) hi)
  have ht : Tendsto t u (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hp.mono (fun ε hε => (he ε hε).2.2.bound.le)) hi)
  have hv : Tendsto (fun ε => (l ε,a ε,g ε,t ε)) u (𝓝 (0,0,L,0)) :=
    hl.prodMk_nhds (ha.prodMk_nhds ((show Tendsto g u (𝓝 L) from hL).prodMk_nhds ht))
  refine ⟨L,?_⟩
  rw [fibre,frequently_map]
  apply (hv.prodMk (show Tendsto id u (𝓝[>] (0:ℝ)) from hu)).frequently
  exact (hp.mono (fun ε hε => ⟨(he ε hε).1,(he ε hε).2.2⟩)).frequently

end Times
end STLC3
