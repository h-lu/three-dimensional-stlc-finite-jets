/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MonicFamily

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Sturm
open Polynomial Companion
variable {d : ℕ}

lemma taylor_penultimate (p : ℝ[X]) (hd : p.natDegree = d+1) (hp : p.Monic) (u : ℝ) :
    (taylor u p).coeff d = p.coeff d + u * (d+1:ℝ) := by
  have he : taylor u p = ∑ i ∈ Finset.range (d+1+1), C (p.coeff i)*(X+C u)^i := by
    conv => lhs; rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd.le)]
    simp [taylor_apply,Polynomial.mul_comp,pow_comp]
  rw [he,finsetSum_coeff,Finset.sum_range_succ,Finset.sum_range_succ]
  have hzero : (∑ i ∈ Finset.range d, (C (p.coeff i)*(X+C u)^i).coeff d) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [coeff_C_mul,coeff_X_add_C_pow,Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
    simp
  have hhead : p.coeff (d+1) = 1 := by rw [← hd,coeff_natDegree,hp.leadingCoeff]
  rw [hzero,zero_add,coeff_C_mul,coeff_X_add_C_pow,coeff_C_mul,coeff_X_add_C_pow,hhead]
  simp [Nat.choose_succ_self_right]

/-- Translate a prepared monic polynomial by its mean root, so that
the coefficient just below the leading one vanishes identically. -/
theorem depress {c : ℝ → Coeff (d+1)} (hc : AnalyticAt ℝ c 0) (hc₀ : c 0 = 0) :
    ∃ (u : ℝ → ℝ) (q : ℝ → Coeff (d+1)),
      AnalyticAt ℝ u 0 ∧ u 0 = 0 ∧ (∀ i, AnalyticAt ℝ (fun x => q x i) 0) ∧
      q 0 = 0 ∧ (∀ x, q x (Fin.last d) = 0) ∧
      ∀ x y, poly (q x) y = poly (c x) (y + u x) := by
  let p := fun x => monicPoly (c x)
  let u := fun x => -(p x).coeff d / (d+1:ℝ)
  have hd : (d+1:ℝ) ≠ 0 := by positivity
  have hp : Family p := Family.of_coeff hc
  have hu : AnalyticAt ℝ u 0 := (hp.coeff d).fun_neg.fun_div analyticAt_const hd
  have hu₀ : u 0 = 0 := by simp [u,p,hc₀,monicPoly,series,coeff_X_pow]
  let r := fun x => taylor (u x) (p x)
  let q := fun x (i : Fin (d+1)) => (r x).coeff i
  have he (x : ℝ) : monicPoly (q x) = r x :=
    reconstruct (by simp [r,p]) (by rw [Monic]; simp [r,p,(monic_monic _).leadingCoeff])
  refine ⟨u,q,hu,hu₀,fun i => (hp.translate hu).coeff i,?_,?_,?_⟩
  · funext i
    simp [q,r,p,hu₀,hc₀,monic_coeff]
  · intro x
    change (taylor (u x) (p x)).coeff d = 0
    rw [taylor_penultimate _ (degree_monic (c x)) (monic_monic _) _,show
      u x * (d+1:ℝ) = -(p x).coeff d from div_mul_cancel₀ _ hd,add_neg_cancel]
  · intro x y
    rw [← monic_eval,he,taylor_eval,monic_eval]

lemma multiplicity_drop {c : Coeff (d+1)} (hc : c ≠ 0) (hl : c (Fin.last d) = 0) (a : ℝ) :
    rootMultiplicity a (monicPoly c) < d+1 := by
  by_contra! h
  have he := eq_of_monic_of_dvd_of_natDegree_le
    ((monic_X_sub_C a).pow _) (monic_monic c) ((monicPoly c).pow_rootMultiplicity_dvd a)
    (by rw [degree_monic,natDegree_pow,natDegree_X_sub_C,mul_one]; exact h)
  have hk := congrArg natDegree he
  rw [degree_monic,natDegree_pow,natDegree_X_sub_C,mul_one] at hk
  rw [← hk,sub_eq_add_neg,← map_neg] at he
  have hz : (monicPoly c).coeff d = 0 := (monic_coeff _ (Fin.last d)).trans hl
  rw [he,coeff_X_add_C_pow,Nat.choose_succ_self_right,Nat.add_sub_cancel_left,
    pow_one,mul_eq_zero] at hz
  have ha := neg_eq_zero.mp (hz.resolve_right (by positivity))
  rw [ha,neg_zero,map_zero,add_zero] at he
  apply hc
  funext i
  rw [← monic_coeff c i,he,coeff_X_pow,ite_eq_right i.isLt.ne]
  rfl

end Sturm
end STLC3
