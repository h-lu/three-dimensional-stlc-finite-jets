/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ParamIndex
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Sturm
open Polynomial

def combine (s : SignType) (u v w : ℝ) :=
  (1-(s:ℝ)^2)*u + ((s:ℝ)/2)*v + (3*(s:ℝ)^2/2-1)*w

lemma combine_eval (s t : SignType) (u : ℝ) :
    combine s u ((t:ℝ)*u) ((t:ℝ)*((t:ℝ)*u)) = if t = s then u else 0 := by
  cases s <;> cases t <;> norm_num [combine] <;> ring

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {l : Filter E} {p : E → ℝ[X]} {g : ι → E → ℝ[X]}

open Classical in
def countSigns (a b : ℝ) (p : E → ℝ[X]) (g : ι → E → ℝ[X]) (σ : ι → SignType)
    (s : Finset ι) (r : E → ℝ[X]) (x : E) :=
  sumIn (p x).roots.toFinset a b (fun y =>
    if ∀ i ∈ s, SignType.sign ((g i x).eval y) = σ i then sgn ((r x).eval y) else 0)

/-- Weighted sign queries constrained to any prescribed pattern. -/
theorem Stable.count (h : Stable l) (hab : a < b) (hp : Family p)
    (hg : ∀ i, Family (g i)) (σ : ι → SignType) (s : Finset ι) {r : E → ℝ[X]}
    (hr : Family r) : Fixed l (countSigns a b p g σ s r) := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty =>
    refine ((h.index_fixed hab hp (hp.deriv.mul hr)).map (·/2)).congr
      (Eventually.of_forall ?_)
    intro x
    simp only [countSigns,Finset.notMem_empty,IsEmpty.forall_iff,implies_true,ite_true,query]
    ring
  | @insert i s hi ih =>
    have h₁ := (hg i).mul hr
    have h₂ := (hg i).mul h₁
    refine (((ih hr).map₂ (ih h₁) (fun u v => combine (σ i) u v)).map₂
      (ih h₂) (fun f w => f w)).congr (Eventually.of_forall ?_)
    intro x
    simp only [combine,countSigns,sumIn,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro y _
    simp only [Finset.forall_mem_insert,eval_mul,sgn_mul]
    by_cases hy : y ∈ Ioo a b
    · by_cases hs : ∀ j ∈ s, SignType.sign ((g j x).eval y) = σ j
      · simp only [hy,eq_true hs,and_true,ite_true]
        exact combine_eval (σ i) (SignType.sign ((g i x).eval y)) (sgn ((r x).eval y))
      · simp [hs]
    · simp [hy]


theorem Stable.root_pattern [Finite ι] (h : Stable l) (hab : a < b) (hp : Family p)
    (hp' : ∀ᶠ x in l, p x ≠ 0) (hg : ∀ i, Family (g i)) (σ : ι → SignType) :
    Fixed l (fun x => ∃ y ∈ Ioo a b, (p x).eval y = 0 ∧
      ∀ i, SignType.sign ((g i x).eval y) = σ i) := by
  classical
  let := Fintype.ofFinite ι
  refine ((h.count hab hp hg σ Finset.univ (Family.const 1)).map (fun v => 0 < v)).congr ?_
  filter_upwards [hp'] with x hx
  apply propext
  simp only [countSigns,sumIn,Finset.mem_univ,forall_true_left,eval_one,sgn_one]
  rw [Finset.sum_pos_iff_of_nonneg (fun y _ => by split_ifs <;> simp)]
  simp only [Multiset.mem_toFinset,mem_roots hx,IsRoot]
  apply exists_congr
  intro y
  by_cases hy : y ∈ Ioo a b
  · simp [hy]
    intro _
    split <;> simp [*]
  · simp [hy]

end Sturm
end STLC3
