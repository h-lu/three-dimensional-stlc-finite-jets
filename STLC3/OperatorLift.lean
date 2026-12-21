/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Superposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


/-! Evaluate a convergent real analytic germ in one operator argument.
Each scalar slot of a multilinear coefficient contributes either the
ordinary parameter or a single operator acting on the remaining slots.
No multiplication of two distinct operators is commuted. -/

namespace OperatorLift

abbrev Scalar (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n => E × ℝ) ℝ

abbrev Arg (E V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := E × (V →L[ℝ] V)

abbrev Vector (E V : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) :=
  (Fin n → Arg E V) →ₘₗ[ℝ] V

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

def step (A : Scalar E n →ₗ[ℝ] Vector E V n) (p : Scalar E (n+1)) :
    Arg E V →ₗ[ℝ] Vector E V n where
  toFun a := A (p.curryLeft (a.1,0)) +
    a.2.toLinearMap.compMultilinearMap (A (p.curryLeft (0,1)))
  map_add' a b := by
    ext f
    have he : ((a+b).1,(0:ℝ)) = (a.1,0) + (b.1,0) := by simp
    simp only [he,map_add,add_apply,LinearMap.compMultilinearMap_apply,
      ContinuousLinearMap.coe_coe,Prod.snd_add]
    abel
  map_smul' c a := by
    ext f
    have he : ((c • a).1,(0:ℝ)) = c • (a.1,0) := by simp
    simp only [he,map_smul,add_apply,smul_apply,LinearMap.compMultilinearMap_apply,
      ContinuousLinearMap.coe_coe,RingHom.id_apply,smul_add]
    rfl

lemma step_apply (A : Scalar E n →ₗ[ℝ] Vector E V n) (p : Scalar E (n+1))
    (a : Arg E V) (f : Fin n → Arg E V) :
    step A p a f = A (p.curryLeft (a.1,0)) f + a.2 (A (p.curryLeft (0,1)) f) := rfl

def raise (A : Scalar E n →ₗ[ℝ] Vector E V n) :
    Scalar E (n+1) →ₗ[ℝ] Vector E V (n+1) where
  toFun p := (step A p).uncurryLeft
  map_add' p q := by
    ext f
    have he (a : E × ℝ) : (p+q).curryLeft a = p.curryLeft a + q.curryLeft a := rfl
    simp only [LinearMap.uncurryLeft_apply,step_apply,he,map_add,add_apply]
    abel
  map_smul' c p := by
    ext f
    have he (a : E × ℝ) : (c • p).curryLeft a = c • p.curryLeft a := rfl
    simp only [LinearMap.uncurryLeft_apply,step_apply,he,map_smul,
      smul_apply,RingHom.id_apply,smul_add]

lemma raise_apply (A : Scalar E n →ₗ[ℝ] Vector E V n) (p : Scalar E (n+1))
    (f : Fin (n+1) → Arg E V) :
    raise A p f = A (p.curryLeft ((f 0).1,0)) (Fin.tail f) +
      (f 0).2 (A (p.curryLeft (0,1)) (Fin.tail f)) := rfl


def base (e : V) : Scalar E 0 →ₗ[ℝ] Vector E V 0 where
  toFun p := MultilinearMap.constOfIsEmpty (RingHom.id ℝ) _ (p.curry0 • e)
  map_add' p q := by
    ext f
    change (p.curry0 + q.curry0) • e = p.curry0 • e + q.curry0 • e
    rw [add_smul]
  map_smul' c p := by
    ext f
    change (c * p.curry0) • e = c • p.curry0 • e
    rw [mul_smul]

def lift (e : V) (n : ℕ) : Scalar E n →ₗ[ℝ] Vector E V n :=
  Nat.rec (motive := fun n => Scalar E n →ₗ[ℝ] Vector E V n)
    (base e) (fun _ => raise) n

lemma lift_zero (e : V) (p : Scalar E 0) (f : Fin 0 → Arg E V) :
    lift e 0 p f = p.curry0 • e := rfl

lemma lift_succ (e : V) (p : Scalar E (n+1)) (f : Fin (n+1) → Arg E V) :
    lift e (n+1) p f = lift e n (p.curryLeft ((f 0).1,0)) (Fin.tail f) +
      (f 0).2 (lift e n (p.curryLeft (0,1)) (Fin.tail f)) := rfl

lemma lift_bound (e : V) (p : Scalar E n) (f : Fin n → Arg E V) :
    ‖lift e n p f‖ ≤ (2^n * ‖e‖ * ‖p‖) * ∏ i, ‖f i‖ := by
  induction n with
  | zero =>
    rw [lift_zero,norm_smul,p.curry0_norm,Finset.prod_of_isEmpty,pow_zero,one_mul,mul_one,
      mul_comm]
  | succ n ih =>
    let a := f 0
    have h₁ : ‖(a.1,(0:ℝ))‖ ≤ ‖a‖ := by
      rw [Prod.norm_def,Prod.norm_def,norm_zero]
      exact max_le_max le_rfl (norm_nonneg _)
    have h₂ : ‖((0:E),(1:ℝ))‖ = 1 := by simp [Prod.norm_def]
    have h₃ : ‖a.2‖ ≤ ‖a‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    have h₄ := p.curryLeft.le_opNorm ((0:E),1)
    rw [p.curryLeft_norm,h₂,mul_one] at h₄
    have h₅ := p.curryLeft.le_opNorm (a.1,0)
    rw [p.curryLeft_norm] at h₅
    have h₆ := h₅.trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
    have h₇ : 0 ≤ ∏ i, ‖Fin.tail f i‖ := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
    have h₈ : 0 ≤ (2:ℝ)^n * ‖e‖ := by positivity
    rw [lift_succ,Fin.prod_univ_succ]
    refine (norm_add_le _ _).trans ((add_le_add
      ((ih _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₆ h₈) h₇))
      ((a.2.le_opNorm _).trans (mul_le_mul h₃ ((ih _ _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ h₈) h₇))
        (norm_nonneg _) (norm_nonneg _)))).trans_eq ?_)
    simp only [Fin.tail,a]
    ring

end OperatorLift
end STLC3
