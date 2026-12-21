/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GermOrder

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Param
open Sturm Polynomial

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {x : E} {z : H}
    {p : E → ℝ[X]}

/-- Polynomial with locally analytic coefficients, at any base point. -/
structure FamilyAt (p : E → ℝ[X]) (x : E) : Prop where
  deg : ∃ n, ∀ y, (p y).natDegree ≤ n
  coeff : ∀ n, AnalyticAt ℝ (fun y => (p y).coeff n) x

lemma family_iff : FamilyAt p 0 ↔ Family p :=
  ⟨fun h => ⟨h.deg,h.coeff⟩, fun h => ⟨h.deg,h.coeff⟩⟩

namespace FamilyAt

lemma comp {f : H → E} (hp : FamilyAt p x) (hf : AnalyticAt ℝ f z) (he : f z = x) :
    FamilyAt (fun w => p (f w)) z := by
  obtain ⟨n,hn⟩ := hp.deg
  exact ⟨⟨n,fun w => hn _⟩,fun i => (hp.coeff i).comp_of_eq hf he⟩

lemma near (hp : FamilyAt p x) : ∀ᶠ z in 𝓝 x, FamilyAt p z := by
  obtain ⟨n,hn⟩ := hp.deg
  filter_upwards [eventually_all.mpr (fun i : Fin (n+1) =>
    (hp.coeff i).eventually_analyticAt)] with z h
  refine ⟨hp.deg,fun k => ?_⟩
  by_cases hk : k < n+1
  · exact h ⟨k,hk⟩
  have he (w : E) : (p w).coeff k = 0 :=
    coeff_eq_zero_of_natDegree_lt ((hn w).trans_lt (by omega))
  simp only [he]
  exact analyticAt_const

lemma eval (hp : FamilyAt p x) {y : E → ℝ} (hy : AnalyticAt ℝ y x) :
    AnalyticAt ℝ (fun z => (p z).eval (y z)) x := by
  obtain ⟨n,hn⟩ := hp.deg
  have he (z : E) := eval_eq_sum_range' (Nat.lt_succ_of_le (hn z)) (y z)
  simp only [he]
  exact Finset.analyticAt_fun_sum (f := fun i z => (p z).coeff i * y z ^ i)
    _ (fun i _ => (hp.coeff _).fun_mul (hy.fun_pow _))

lemma joint (hp : FamilyAt p x) (a : ℝ) :
    AnalyticAt ℝ (fun z : E × ℝ => (p z.1).eval z.2) (x,a) :=
  (hp.comp (analytic_fst (x,a)) rfl).eval (analytic_snd _)

end FamilyAt

lemma poly_germ {q : ℝ[X]} (hq : q ≠ 0) (a : ℝ) : ¬∀ᶠ y in 𝓝 a, q.eval y = 0 := by
  intro he
  obtain ⟨v,hv,h⟩ := root_order hq a
  have ht : Tendsto (fun t => t+a) (𝓝 (0:ℝ)) (𝓝 a) := by
    simpa using (show ContinuousAt (fun t => t+a) 0 by fun_prop).tendsto
  exact hv (h.unique ((Leading.zero _).congr ((ht.eventually he).mono (fun _ h => h.symm))))

lemma from_positive {α : Type*} {l : Filter α} [l.NeBot] {r : α → ℝ}
    (hr : Tendsto r l (𝓝[>] 0)) {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) {σ : SignType}
    (h : ∀ᶠ j in l, SignType.sign (f (r j)) = σ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), SignType.sign (f t) = σ := by
  obtain ⟨s,hs⟩ := stable_positive f hf
  obtain ⟨j,hj,hj'⟩ := (h.and (hr.eventually hs)).exists
  exact hs.mono (fun t he => he.trans (hj'.symm.trans hj))

lemma pow_near {n : ℕ} (hn : 0 < n) :
    Tendsto (fun t : ℝ => t^n) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,eventually_mem_nhdsWithin.mono (fun t ht => pow_pos (show 0 < t from ht) n)⟩
  simpa [hn.ne'] using (show ContinuousAt (fun t : ℝ => t^n) 0 by fun_prop).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))

end Param
end STLC3
