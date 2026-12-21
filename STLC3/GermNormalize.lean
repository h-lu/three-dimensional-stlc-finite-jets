/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GermSplit
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace AnalyticGerm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] {p : E}

lemma split_succ {f : E × (H × ℝ) → ℝ} (hf : AnalyticAt ℝ f (p,0))
    (ih : ∀ g : E × H → ℝ, AnalyticAt ℝ g (p,0) → Split g p) : Split f p := by
  classical
  let k := fun z : (E × H) × ℝ => (z.1.1,z.1.2,z.2)
  let j := fun z : E × (H × ℝ) => ((z.1,z.2.1),z.2.2)
  have hk : AnalyticAt ℝ k ((p,0),0) :=
    ((analytic_fst _).comp (analytic_fst _)).prod
      (((analytic_snd _).comp (analytic_fst _)).prod (analytic_snd _))
  have hj : AnalyticAt ℝ j (p,0) :=
    ((analytic_fst _).prod ((analytic_fst _).comp (analytic_snd _))).prod
      ((analytic_snd _).comp (analytic_snd _))
  obtain ⟨d,_,a,b,ha,hb,he,ho⟩ := uniform_truncation (p := (p,0)) (hf.comp_of_eq hk rfl)
  let g := fun (i : Fin d) z => a z i
  have hg (i : Fin d) : AnalyticAt ℝ (g i) (p,0) :=
    ((ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).analyticAt _).comp ha
  have hc (i : Fin d) : Observed (f ∘ k) (p,0) (g i) := by
    intro r hr
    obtain ⟨C,hC,hh⟩ := ho r hr
    refine ⟨C,hC,?_⟩
    filter_upwards [hh] with x hx
    obtain ⟨t,ht,he⟩ := hx
    exact ⟨t,by simpa using ht,((norm_le_pi_norm (a x) i).trans he)⟩
  unfold Split at ih
  choose ι ht u v hu hv hn hq using fun i => ih _ (hg i)
  let : ∀ i, Fintype (ι i) := ht
  let W := fun (i : Fin d) (z : E × (H × ℝ)) => z.2.2 ^ i.val + z.2.2 ^ d * b i (j z)
  let π := fun z : E × (H × ℝ) => (z.1,z.2.1)
  have hπ : AnalyticAt ℝ π (p,0) :=
    (analytic_fst _).prod ((analytic_fst _).comp (analytic_snd _))
  have hW (i : Fin d) : AnalyticAt ℝ (W i) (p,0) := by
    have ht := (analytic_snd _).comp (analytic_snd (p,(0:H × ℝ)))
    exact (ht.fun_pow i.val).fun_add ((ht.fun_pow d).fun_mul ((hb i).comp_of_eq hj rfl))
  refine ⟨Σ i, ι i,inferInstance,fun s => u s.1 s.2,fun s z => v s.1 s.2 (π z) * W s.1 z,
    fun s => hu _ _,fun s => ((hv s.1 s.2).comp_of_eq hπ rfl).fun_mul (hW s.1),
    fun s => (hn s.1 s.2).trans (hc s.1),?_⟩
  filter_upwards [hj.continuousAt.tendsto.eventually he,
    hπ.continuousAt.tendsto.eventually (eventually_all.mpr hq)] with z hz ha'
  change f z = ∑ i, g i (π z) * W i z at hz
  rw [hz,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [ha' i,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)

open Module

lemma split_model (n : ℕ) {f : E × (Fin n → ℝ) → ℝ} (hf : AnalyticAt ℝ f (p,0)) :
    Split f p := by
  induction n with
  | zero => exact Split.trivial hf
  | succ n ih =>
    let e : ((Fin n → ℝ) × ℝ) ≃L[ℝ] (Fin (n+1) → ℝ) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod])
    apply Split.change e
    exact split_succ (hf.comp_of_eq ((analytic_fst _).prod
      ((e.toContinuousLinearMap.analyticAt _).comp (analytic_snd _))) (by simp)) (fun _ h => ih h)

/-- A local version of the finite coefficient representation for analytic
families. Each coefficient is controlled by the values on any given
neighbourhood of the variable origin. -/
theorem normalize {f : E × H → ℝ} (hf : AnalyticAt ℝ f (p,0)) : Split f p := by
  let e : (Fin (finrank ℝ H) → ℝ) ≃L[ℝ] H :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  apply Split.change e
  exact split_model _ (hf.comp_of_eq ((analytic_fst _).prod
    ((e.toContinuousLinearMap.analyticAt _).comp (analytic_snd _))) (by simp))

end AnalyticGerm
end STLC3
