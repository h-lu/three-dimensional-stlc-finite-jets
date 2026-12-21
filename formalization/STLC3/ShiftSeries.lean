/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PreparedAxis
public import STLC3.RootLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

open Polynomial Companion Sturm

variable {K : Base l} {z : α → ℝ} {d : ℕ}

lemma Base.sum {ι : Type} (K : Base l) {a : ι → α → ℝ}
    (s : Finset ι) (ha : ∀ i, K.known (a i)) : K.known (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using K.const 0
  | @insert i s hi ih => simpa [hi] using K.add (ha i) ih

lemma known_monic {c : α → Coeff d} (hc : ∀ i, K.known (fun x => c x i)) (i : ℕ) :
    K.known (fun x => (monicPoly (c x)).coeff i) := by
  rcases lt_trichotomy i d with h|h|h
  · exact K.congr (hc ⟨i,h⟩) (Eventually.of_forall fun x => (monic_coeff _ ⟨i,h⟩).symm)
  · subst i
    simpa only [monic_head] using K.const 1
  simpa only [coeff_eq_zero_of_natDegree_lt (p := monicPoly _) ((degree_monic _).trans_lt h)]
    using K.const 0

lemma known_shift {c : α → Coeff d} (hc : ∀ i, K.known (fun x => c x i)) (hz : K.known z)
    (j : ℕ) : K.known (fun x => (taylor (z x) (monicPoly (c x))).coeff j) := by
  have he (x : α) : taylor (z x) (monicPoly (c x)) =
      ∑ i ∈ Finset.range (d+1), C ((monicPoly (c x)).coeff i) * (X+C (z x))^i := by
    conv => lhs; rw [(monicPoly (c x)).as_sum_range_C_mul_X_pow' (by simp : _ < d+1)]
    simp [taylor_apply,Polynomial.mul_comp,pow_comp]
  simp only [he,finsetSum_coeff,coeff_C_mul,coeff_X_add_C_pow]
  exact K.sum _ (a := fun (i : ℕ) x => (monicPoly (c x)).coeff i * (z x ^ (i-j) * (i.choose j : ℝ)))
    (fun i => K.mul (known_monic hc i) (K.mul (K.pow hz (i-j)) (K.const (i.choose j : ℝ))))

def shifted (d : ℕ) (b : ℝ) (y : Coeff d × ℝ) : ℝ := (series y.1).eval (y.2 + b)

lemma shifted_analytic (q : Coeff d) (b : ℝ) : AnalyticAt ℝ (shifted d b) (q,0) := by
  unfold shifted series
  simp only [eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X]
  exact Finset.analyticAt_fun_sum (f := fun i (y : Coeff d × ℝ) => y.1 i * (y.2+b)^i.val) _
    (fun i _ => (((ContinuousLinearMap.proj i : Coeff d →L[ℝ] ℝ).analyticAt _).comp
      (analytic_fst _)).fun_mul (((analytic_snd _).fun_add analyticAt_const).fun_pow _))

lemma shifted_lead {q : Coeff (d+2)} (hq : q ≠ 0) (hz : q ⟨d,by omega⟩ = 0)
    {b : ℝ} (hb : b ≠ 0) :
    ∃ k < d+1, ∃ r, r ≠ 0 ∧ Leading k (fun t => shifted (d+2) b (q,t)) r := by
  have hn : series q ≠ 0 := by
    intro he
    apply hq
    funext i
    rw [← series_coeff q i,he,coeff_zero]
    rfl
  refine ⟨_,?_,root_order hn b⟩
  by_contra! h
  have hm : (series q).natDegree ≤ d+1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    exact fun n hn => series_other _ hn
  have he := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
    ((monic_X_sub_C b).pow (d+1)) (dvd_trans (pow_dvd_pow _ h) ((series q).pow_rootMultiplicity_dvd b))
    (by rw [natDegree_pow,natDegree_X_sub_C,mul_one]; exact hm)
  have hc : (series q).coeff d = 0 := (series_coeff q ⟨d,by omega⟩).trans hz
  rw [he,coeff_C_mul,sub_eq_add_neg,← map_neg,coeff_X_add_C_pow,Nat.choose_succ_self_right,
    Nat.add_sub_cancel_left,pow_one] at hc
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hn)
    (mul_ne_zero (neg_ne_zero.mpr hb) (by positivity)) hc

lemma shifted_value (p : ℝ[X]) (hd : p.natDegree < d) {s a : ℝ} (hs : s ≠ 0)
    (ha : a ≠ 0) (b t : ℝ) :
    a * shifted d b ((fun i => p.coeff i * s^i.val / a), t/s - b) = p.eval t := by
  unfold shifted series
  simp only [sub_add_cancel,eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X,Finset.mul_sum]
  conv => rhs; rw [p.as_sum_range_C_mul_X_pow' hd]
  simp only [eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X]
  rw [← Fin.sum_univ_eq_sum_range (fun i => p.coeff i * t^i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_pow]
  field_simp

end Tame
end STLC3
