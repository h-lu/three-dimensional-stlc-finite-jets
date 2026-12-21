/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Nakayama
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace AnalyticGerm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def restrictZero : A (E × ℝ) →+* A E :=
  pull (analyticAt_id.prod (analyticAt_const (v := (0:ℝ)))) rfl

def coord (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : A (E × ℝ) :=
  mk (analytic_snd _)

lemma coord_jacobson : coord E ∈ Ring.jacobson (A (E × ℝ)) := by
  apply Ring.mem_jacobson_iff.mpr
  intro y
  apply unit_of_eval
  simp [coord]

lemma tail_exists (f : A (E × ℝ)) :
    ∃ t : A (E × ℝ), f = lift (restrictZero f) + coord E * t := by
  apply cases_mk f
  intro g hg
  have hc : AnalyticAt ℝ (fun z : E × ℝ => g (z.1,0)) 0 :=
    hg.comp_of_eq ((analytic_fst _).prod analyticAt_const) rfl
  obtain ⟨u,hu,_,he⟩ := Division.last (hg.fun_sub hc)
    (Eventually.of_forall fun x => sub_self (g (x,0)))
  refine ⟨mk hu,?_⟩
  change mk hg = mk (hc.fun_add ((analytic_snd _).fun_mul hu))
  apply mk_eq.mpr
  filter_upwards [he] with x hx
  exact sub_eq_iff_eq_add'.mp hx

def tail (f : A (E × ℝ)) : A (E × ℝ) := (tail_exists f).choose

lemma steps (f : A (E × ℝ)) (i : ℕ) :
    tail^[i] f = lift (restrictZero (tail^[i] f)) + coord E * tail^[i+1] f := by
  rw [Function.iterate_succ_apply']
  exact (tail_exists _).choose_spec

theorem expansion [FiniteDimensional ℝ E] (f : A (E × ℝ)) :
    ∃ d : ℕ, 0 < d ∧ ∃ (a : Fin d → A E) (b : Fin d → A (E × ℝ)),
      f = ∑ i : Fin d, lift (a i) * (coord E ^ i.val + coord E ^ d * b i) := by
  let := noetherian (E × ℝ)
  let g := fun i => tail^[i] f
  let c := fun i => lift (H := ℝ) (restrictZero (g i))
  obtain ⟨d,hd,b,hb⟩ := finite_tail g c coord_jacobson (steps f)
  have ht := expand_tail g c (steps f) d
  refine ⟨d,hd,fun i => restrictZero (g i.val),b,?_⟩
  change g 0 = _
  rw [ht,hb,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold c
  ring


variable [FiniteDimensional ℝ E] {f : E × ℝ → ℝ}

/-- A finite Taylor truncation in the scalar variable with analytic
remainder in the ideal of the retained coefficients. -/
theorem truncate_zero (hf : AnalyticAt ℝ f 0) :
    ∃ d : ℕ, 0 < d ∧ ∃ (a : Fin d → E → ℝ) (b : Fin d → E × ℝ → ℝ),
      (∀ i, AnalyticAt ℝ (a i) 0) ∧ (∀ i, AnalyticAt ℝ (b i) 0) ∧
      ∀ᶠ z in 𝓝 (0:E × ℝ),
        f z = ∑ i : Fin d, a i z.1 * (z.2 ^ i.val + z.2 ^ d * b i z) := by
  obtain ⟨d,hd,a,b,he⟩ := expansion (mk hf)
  refine ⟨d,hd,fun i => rep (a i),fun i => rep (b i),
    fun i => analytic _,fun i => analytic _,?_⟩
  let F := fun (i : Fin d) (z : E × ℝ) =>
    rep (a i) z.1 * (z.2^i.val + z.2^d * rep (b i) z)
  have hF (i : Fin d) : AnalyticAt ℝ (F i) 0 :=
    ((analytic (a i)).comp_of_eq (f := Prod.fst) (analytic_fst _) rfl).fun_mul
      (((analytic_snd _).fun_pow _).fun_add (((analytic_snd _).fun_pow _).fun_mul (analytic _)))
  apply (mk_eq (hf := hf) (hg := Finset.analyticAt_fun_sum Finset.univ
    (fun i _ => hF i))).mp
  rw [mk_sum hF,he]
  apply Finset.sum_congr rfl
  intro i _
  change _ = lift (H := ℝ) (mk (analytic (a i))) *
    (coord E ^ i.val + coord E ^ d * mk (analytic (b i)))
  rw [mk_rep,mk_rep]

theorem truncate {p : E} (hf : AnalyticAt ℝ f (p,0)) :
    ∃ d : ℕ, 0 < d ∧ ∃ (a : Fin d → E → ℝ) (b : Fin d → E × ℝ → ℝ),
      (∀ i, AnalyticAt ℝ (a i) p) ∧ (∀ i, AnalyticAt ℝ (b i) (p,0)) ∧
      ∀ᶠ z in 𝓝 (p,(0:ℝ)),
        f z = ∑ i : Fin d, a i z.1 * (z.2 ^ i.val + z.2 ^ d * b i z) := by
  let h := fun z : E × ℝ => (z.1+p,z.2)
  let k := fun z : E × ℝ => (z.1-p,z.2)
  have hh : AnalyticAt ℝ h 0 := ((analytic_fst _).fun_add analyticAt_const).prod (analytic_snd _)
  have hk : AnalyticAt ℝ k (p,0) := ((analytic_fst _).fun_sub analyticAt_const).prod (analytic_snd _)
  have he : k (p,0) = 0 := by simp [k]
  obtain ⟨d,hd,a,b,ha,hb,hf'⟩ := truncate_zero (hf.comp_of_eq hh (by simp [h]))
  refine ⟨d,hd,fun i x => a i (x-p),fun i => b i ∘ k,?_,fun i => (hb i).comp_of_eq hk he,?_⟩
  · exact fun i => (ha i).comp_of_eq (analyticAt_id.fun_sub analyticAt_const) (sub_self p)
  have ht := hk.continuousAt.tendsto
  rw [he] at ht
  filter_upwards [ht.eventually hf'] with z hz
  simpa only [h,k,Function.comp_apply,sub_add_cancel,Prod.mk.eta] using hz

end AnalyticGerm
end STLC3
