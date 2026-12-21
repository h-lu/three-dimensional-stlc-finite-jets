/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SturmIndex
public import STLC3.Companion
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Sturm
open Polynomial

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {p q : E → ℝ[X]}

/-- Polynomial families with uniformly bounded degree and coefficients
analytic at the base point. Leading coefficients may vanish. -/
structure Family (p : E → ℝ[X]) : Prop where
  deg : ∃ n, ∀ x, (p x).natDegree ≤ n
  coeff : ∀ n, AnalyticAt ℝ (fun x => (p x).coeff n) 0

namespace Family

lemma const (p : ℝ[X]) : Family (fun _ : E => p) :=
  ⟨⟨p.natDegree,fun _ => le_rfl⟩,fun _ => analyticAt_const⟩

lemma scalar {f : E → ℝ} (hf : AnalyticAt ℝ f 0) : Family (fun x => C (f x)) := by
  refine ⟨⟨0,by simp⟩,?_⟩
  intro n
  by_cases hn : n = 0
  · simpa only [hn,coeff_C,ite_true] using hf
  · simp only [coeff_C,hn,ite_false]
    exact analyticAt_const

lemma add (hp : Family p) (hq : Family q) : Family (fun x => p x + q x) := by
  obtain ⟨m,hm⟩ := hp.deg
  obtain ⟨n,hn⟩ := hq.deg
  refine ⟨⟨max m n,fun x => (natDegree_add_le _ _).trans (max_le_max (hm x) (hn x))⟩,?_⟩
  intro i
  simp only [coeff_add]
  exact (hp.coeff i).fun_add (hq.coeff i)

lemma sub (hp : Family p) (hq : Family q) : Family (fun x => p x - q x) := by
  obtain ⟨m,hm⟩ := hp.deg
  obtain ⟨n,hn⟩ := hq.deg
  refine ⟨⟨max m n,fun x => (natDegree_sub_le _ _).trans (max_le_max (hm x) (hn x))⟩,?_⟩
  intro i
  simp only [coeff_sub]
  exact (hp.coeff i).fun_sub (hq.coeff i)

lemma mul (hp : Family p) (hq : Family q) : Family (fun x => p x * q x) := by
  obtain ⟨m,hm⟩ := hp.deg
  obtain ⟨n,hn⟩ := hq.deg
  refine ⟨⟨m+n,fun x => natDegree_mul_le.trans (Nat.add_le_add (hm x) (hn x))⟩,?_⟩
  intro i
  simp only [coeff_mul]
  exact Finset.analyticAt_fun_sum (f := fun (k : ℕ × ℕ) x => (p x).coeff k.1 * (q x).coeff k.2)
    _ (fun k _ => (hp.coeff _).fun_mul (hq.coeff _))

lemma sum {ι : Type*} (s : Finset ι) (f : ι → E → ℝ[X])
    (hf : ∀ i ∈ s, Family (f i)) : Family (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (E := E) 0
  | @insert a s ha ih =>
    simp only [Finset.forall_mem_insert] at hf
    simp only [Finset.sum_insert ha]
    exact hf.1.add (ih hf.2)

lemma prod {ι : Type*} (s : Finset ι) (f : ι → E → ℝ[X])
    (hf : ∀ i ∈ s, Family (f i)) : Family (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (E := E) 1
  | @insert a s ha ih =>
    simp only [Finset.forall_mem_insert] at hf
    simp only [Finset.prod_insert ha]
    exact hf.1.mul (ih hf.2)

lemma deriv (hp : Family p) : Family (fun x => derivative (p x)) := by
  obtain ⟨n,hn⟩ := hp.deg
  refine ⟨⟨n,fun x => (natDegree_derivative_le _).trans
    ((Nat.sub_le _ _).trans (hn x))⟩,?_⟩
  intro i
  simp only [coeff_derivative]
  exact (hp.coeff _).fun_mul analyticAt_const

lemma comp_fixed (hp : Family p) (u : ℝ[X]) : Family (fun x => (p x).comp u) := by
  obtain ⟨n,hn⟩ := hp.deg
  have he (x : E) : (p x).comp u =
      ∑ i ∈ Finset.range (n+1), C ((p x).coeff i) * u^i := by
    conv => lhs; rw [(p x).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hn x))]
    simp [sum_comp,Polynomial.mul_comp,pow_comp]
  simp only [he]
  exact sum _ (fun i x => C ((p x).coeff i) * u^i)
    (fun i _ => (scalar (hp.coeff i)).mul (const _))

lemma compose (hp : Family p) {u : H → E} (hu : AnalyticAt ℝ u 0) (h₀ : u 0 = 0) :
    Family (fun y => p (u y)) := by
  obtain ⟨n,hn⟩ := hp.deg
  refine ⟨⟨n,fun _ => hn _⟩,?_⟩
  intro i
  exact (show AnalyticAt ℝ (fun x => (p x).coeff i) (u 0) by rw [h₀]; exact hp.coeff i).comp hu

lemma evaluation (hp : Family p) {y : E → ℝ} (hy : AnalyticAt ℝ y 0) :
    AnalyticAt ℝ (fun x => (p x).eval (y x)) 0 := by
  obtain ⟨n,hn⟩ := hp.deg
  have he (x : E) := eval_eq_sum_range' (Nat.lt_succ_of_le (hn x)) (y x)
  simp only [he]
  exact Finset.analyticAt_fun_sum (f := fun i x => (p x).coeff i * y x ^ i)
    _ (fun i _ => (hp.coeff _).fun_mul (hy.fun_pow _))

end Family
end Sturm
end STLC3
