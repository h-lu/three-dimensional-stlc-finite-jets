/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TameAlgebra

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
open Sturm

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {α : Type*} {l : Filter α} {K : Base l} {x : α → E} {A : Set E}

lemma Base.Tuple.compact [FiniteDimensional ℝ E] (hx : K.Tuple x) (hc : IsCompact A)
    (hm : ∀ᶠ a in l, x a ∈ A) : ∃ p ∈ A, Tendsto x l (𝓝 p) := by
  let := K.proper
  let u := Ultrafilter.of l
  have h : A ∈ u.map x := hm.filter_mono (Ultrafilter.of_le l)
  obtain ⟨p,hp,ht⟩ := hc.ultrafilter_le_nhds' _ h
  have hl : Tendsto x u (𝓝 p) := ht
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have he : Tendsto (e ∘ x) l (𝓝 (e p)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact K.finite_limit (Ultrafilter.of_le l)
      (hx ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap))
      (tendsto_pi_nhds.mp ((e.continuous.tendsto p).comp hl) i)
  exact ⟨p,hp,by simpa [Function.comp_def] using (e.symm.continuous.tendsto (e p)).comp he⟩

theorem Func.compact [FiniteDimensional ℝ E] {f : E → F} [DecidablePred (· ∈ A)]
    (hc : IsCompact A) (hs : Rel (· ∈ A)) (hf : ∀ p ∈ A, AnalyticAt ℝ f p) :
    Func (fun x => if x ∈ A then f x else 0) := by
  intro α l K x hx
  obtain ⟨b,hb⟩ := hs K hx
  by_cases he : b
  · have hm : ∀ᶠ a in l, x a ∈ A := hb.mono fun _ ha => ha.mpr he
    obtain ⟨p,hp,ht⟩ := hx.compact hc hm
    exact (hx.apply ht (hf p hp)).congr (hm.mono fun _ ha => (ite_eq_left ha).symm)
  exact (K.tuple_const 0).congr (hb.mono fun _ ha => (ite_eq_right (mt ha.mp he)).symm)

lemma Func.sqrt {f : E → ℝ} (hf : Func f) : Func (fun a => Real.sqrt (f a)) := by
  intro α l K x hx
  have h := (hf K hx).scalar
  apply K.tuple_scalar
  rcases K.dichotomy h (K.const 0) with he|he
  · exact K.congr (K.const 0) (he.mono fun _ ha => (Real.sqrt_eq_zero_of_nonpos ha).symm)
  apply K.congr (K.root (by decide : 0 < 2) h he)
  exact Eventually.of_forall fun _ => by simp [Real.sqrt_eq_rpow]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

lemma Func.inner {f g : E → H} (hf : Func f) (hg : Func g) :
    Func (fun a => inner ℝ (f a) (g a)) := by
  intro α l K x hx
  let b := stdOrthonormalBasis ℝ H
  have h (i) := hf K hx (innerSL ℝ (b i))
  have h' (i) := hg K hx (innerSL ℝ (b i))
  apply K.tuple_scalar
  apply K.congr (K.sum Finset.univ (a := fun i a =>
    Inner.inner ℝ (b i) (f (x a)) * Inner.inner ℝ (b i) (g (x a))) (fun i => K.mul (h i) (h' i)))
  apply Eventually.of_forall
  intro a
  dsimp only
  conv => rhs; rw [← b.sum_inner_mul_inner]
  exact Finset.sum_congr rfl fun _ _ => congrArg (· * _) (real_inner_comm _ _)

lemma Func.norm {f : E → H} (hf : Func f) : Func (fun a => ‖f a‖) := by
  simpa only [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] using (hf.inner hf).sqrt

lemma Rel.closedBall (p : H) (r : ℝ) : Rel (fun z => z ∈ Metric.closedBall p r) :=
  ((Func.id.sub (Func.const p)).norm.le (Func.const r)).congr
    (fun _ => by rw [Metric.mem_closedBall,dist_eq_norm])

lemma Rel.ball (p : H) (r : ℝ) : Rel (fun z => z ∈ Metric.ball p r) :=
  ((Func.id.sub (Func.const p)).norm.lt (Func.const r)).congr
    (fun _ => by rw [Metric.mem_ball,dist_eq_norm])

theorem analytic_local [CompleteSpace F] {f : H → F} {p : H} (hf : AnalyticAt ℝ f p) :
    ∃ g, Func g ∧ f =ᶠ[𝓝 p] g := by
  classical
  obtain ⟨r,hr,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hf.eventually_analyticAt
  refine ⟨_,Func.compact (isCompact_closedBall p r) (Rel.closedBall p r)
    (f := f) (fun _ hx => hh hx),?_⟩
  exact (eventually_mem_set.mpr (closedBall_mem_nhds p hr)).mono fun _ hx => (ite_eq_left hx).symm


theorem analytic_germ [FiniteDimensional ℝ E] [CompleteSpace F] {f : E → F} {p : E}
    (hf : AnalyticAt ℝ f p) : ∃ g, Func g ∧ f =ᶠ[𝓝 p] g := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨g,hg,he⟩ := analytic_local
    (hf.comp_of_eq (e.symm.toContinuousLinearMap.analyticAt (e p)) (e.symm_apply_apply _))
  refine ⟨_,hg.comp (Func.linear e.toContinuousLinearMap),?_⟩
  filter_upwards [(e.continuous.tendsto p).eventually he] with x hx
  simpa using hx
end Tame
end STLC3
