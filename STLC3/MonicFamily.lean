/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AnalyticTests
public import STLC3.Weierstrass
public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Sturm
open Polynomial Companion

variable {d : ℕ}

def series (c : Coeff d) : ℝ[X] := ∑ i, C (c i) * X^i.val
def monicPoly (c : Coeff d) : ℝ[X] := X^d + series c

lemma series_coeff (c : Coeff d) (i : Fin d) : (series c).coeff i = c i := by
  simp only [series,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]

lemma series_other (c : Coeff d) {n : ℕ} (hn : d ≤ n) : (series c).coeff n = 0 := by
  simp only [series,finsetSum_coeff,coeff_C_mul_X_pow]
  exact Finset.sum_eq_zero (fun i _ => ite_eq_right (lt_of_lt_of_le i.isLt hn).ne')

lemma monic_coeff (c : Coeff d) (i : Fin d) : (monicPoly c).coeff i = c i := by
  simp [monicPoly,coeff_X_pow,i.isLt.ne,series_coeff]

lemma monic_head (c : Coeff d) : (monicPoly c).coeff d = 1 := by
  simp [monicPoly,series_other c le_rfl]

@[simp] lemma degree_monic (c : Coeff d) : (monicPoly c).natDegree = d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero _ ((monic_head c).trans_ne one_ne_zero)
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  simp [monicPoly,series_other _ hn.le,coeff_X_pow,hn.ne']

lemma monic_monic (c : Coeff d) : (monicPoly c).Monic := by
  rw [Monic,leadingCoeff,degree_monic,monic_head]

lemma monic_eval (c : Coeff d) (t : ℝ) : (monicPoly c).eval t = poly c t := by
  simp only [monicPoly,poly,series,ev_apply,eval_add,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  exact congrArg (t^d + ·) (Finset.sum_congr rfl (fun _ _ => mul_comm _ _))

lemma reconstruct {p : ℝ[X]} (hd : p.natDegree = d) (hp : p.Monic) :
    monicPoly (fun i : Fin d => p.coeff i.val) = p := by
  ext i
  rcases lt_trichotomy i d with hi|rfl|hi
  · exact monic_coeff _ ⟨i,hi⟩
  · rw [monic_head,← hd,coeff_natDegree,hp.leadingCoeff]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [degree_monic]; exact hi),
      coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E → Coeff d} {p : E → ℝ[X]}

lemma Family.series (hc : ∀ i, AnalyticAt ℝ (fun x => c x i) 0) :
    Family (fun x => Sturm.series (c x)) :=
  Family.sum _ (fun i : Fin d => fun x => C (c x i) * X^i.val)
    (fun i _ => (scalar (hc i)).mul (const _))

lemma Family.monic (hc : ∀ i, AnalyticAt ℝ (fun x => c x i) 0) :
    Family (fun x => monicPoly (c x)) :=
  (const _).add (series hc)

lemma Family.of_coeff (hc : AnalyticAt ℝ c 0) : Family (fun x => monicPoly (c x)) :=
  monic (c := c) (fun i =>
    ((ContinuousLinearMap.proj i : Coeff d →L[ℝ] ℝ).analyticAt _).comp hc)

lemma Family.pow (hp : Family p) (k : ℕ) : Family (fun x => (p x)^k) := by
  induction k with
  | zero => simpa using const (E := E) 1
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul hp

lemma Family.translate (hp : Family p) {u : E → ℝ} (hu : AnalyticAt ℝ u 0) :
    Family (fun x => taylor (u x) (p x)) := by
  obtain ⟨n,hn⟩ := hp.deg
  have he (x : E) : taylor (u x) (p x) =
      ∑ i ∈ Finset.range (n+1), C ((p x).coeff i) * (X+C (u x))^i := by
    conv => lhs; rw [(p x).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hn x))]
    simp [taylor_apply,Polynomial.mul_comp,pow_comp]
  simp only [he]
  exact sum _ (fun i x => C ((p x).coeff i) * (X+C (u x))^i)
    (fun i _ => (scalar (hp.coeff i)).mul (((const X).add (scalar hu)).pow i))

end Sturm
end STLC3
