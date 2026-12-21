/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PairBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hinge.Pairs
open PrefixForm

variable {ι V α : Type*} [Fintype ι] [Fintype α] [LinearOrder ι] [LinearOrder α]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : Data ι V} {P : Pairs α ι} {l dl : ι → ℝ}
    {K S M : ℝ} {W w : Axis} {k dk : ι → State} {k₀ : State} {live : ι → Prop}

def combine (P : Pairs α ι) (A : Data ι V) : EuclideanSpace ℝ α →L[ℝ] V :=
  ∑ a, (EuclideanSpace.proj a).smulRight (P.vector A a)

lemma combine_apply (P : Pairs α ι) (A : Data ι V) (x : EuclideanSpace ℝ α) :
    P.combine A x = ∑ i, x i • P.vector A i := by
  rw [combine,sum_apply]
  rfl

lemma eval_eq (P : Pairs α ι) (A : Data ι V) (x : EuclideanSpace ℝ α) :
    A.H (P.combine A x) (P.combine A x) = eval (P.mixed A) x := by
  simp only [combine_apply,map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,eval,mixed]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [A.symm (P.vector A b)]; ring

def loss (α : Type*) [Fintype α] (K : ℝ) := (Fintype.card α : ℝ) * (4*((K^2*K^2)^2))

theorem upper (hc : P.Coefficients l K S M) (hK : 1 ≤ K)
    (hprice : ∀ i, 0 ≤ l i) (hm : Monotone l) (hder : ∀ i, 0 ≤ dl i)
    (hd₁ : ∀ i, l i ≤ K * dl i) (hd₂ : ∀ i, dl i ≤ K * l i)
    (hs : ∀ i, 0 ≤ A.speed i) (ht : ∑ i, A.speed i ≤ 1/2)
    (hsmall : 2*K^2*K^2*K^2*(∑ i, A.speed i) ≤ 1/8)
    (hξ : ∀ i, ‖A.ξ i‖ ≤ K) (hw : ‖W‖ ≤ K/2) (hW : ‖W‖ * (2*K^2*K^2) ≤ 1/2)
    (hk : ∀ i, ‖k i‖ ≤ K) (hdk : ∀ i, ‖dk i‖ ≤ K*A.speed i)
    (hstart : ∀ i, k i = k₀ + before dk i)
    (h : Charged A live l (w.comp A.D)) (hd : Charged A live dl (A.differentiated W))
    (ha : ∀ a, live (P.i a) ∧ live (P.j a))
    (hn : ∀ i, w (k i) = 1) (hv : ∀ a, ∃ t : ℝ, A.D (P.vector A a) = t • k (P.i a))
    (x : EuclideanSpace ℝ α) :
    A.H (P.combine A x) (P.combine A x) ≤ (∑ i, (x i)^2 * P.diag A i) +
      loss α K * M * S * ‖x‖^2 := by
  have hn₀ := zero_le_one.trans hK
  have hKK : K ≤ K^2 := by rw [sq]; exact le_mul_of_one_le_right hn₀ hK
  have h₁ := hc.row_estimate hn₀ hprice hm hξ
  have h₂ := hc.derivative (dl := dl) hn₀ (fun i => by
    rw [abs_of_nonneg (hder i)]; exact hd₂ i)
  have h₃ := from_charges h hd ha hn hv
  rw [eval_eq]
  refine (PrefixForm.upper (hK.trans hKK) hc.pos hc.big hprice hm hs
    (fun i => mul_nonneg (hder i) (hs i)) ?_ (fun i => (hk i).trans hKK)
    (fun i => (hdk i).trans (mul_le_mul_of_nonneg_right hKK (hs i))) ?_
    (by rw [norm_neg]; exact hW) (ht.trans (by norm_num)) hsmall hstart
    (fun i => (after_estimate hξ hn₀ hs ht hw i).trans hKK)
    (fun a => (h₁ a).1) (fun a => (h₁ a).2.trans (mul_le_mul_of_nonneg_right hKK hc.pos))
    (hc.cost hprice) (fun a => (h₂ a).trans (mul_le_mul_of_nonneg_right hKK hc.pos))
    (fun a => (hc.coeff a).trans (mul_le_mul_of_nonneg_right hKK (zero_le_one.trans hc.big)))
    P.mono.monotone (fun a b => A.symm _ _) h₃ x).trans_eq ?_
  · intro i
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hd₁ i).trans (mul_le_mul_of_nonneg_right hKK
      (hder i))) (hs i)
  · intro i
    rw [Data.changeRow,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hs i),mul_comm]
    exact mul_le_mul_of_nonneg_right ((hξ i).trans hKK) (hs i)
  · simp only [loss,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
    ring

end Hinge.Pairs
end STLC3
