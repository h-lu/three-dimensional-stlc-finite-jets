/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OperatorLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace OperatorLift

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {n : ℕ} {e : V} {x : E} {y : ℝ} {T S : V →L[ℝ] V}

def diag (p : Scalar E n) (z : E × ℝ) := p (fun _ => z)

def eval (e : V) (p : Scalar E n) (x : E) (T : V →L[ℝ] V) :=
  lift e n p (fun _ => (x,T))

lemma diag_zero (p : Scalar E 0) (z : E × ℝ) : diag p z = p.curry0 := by
  rw [ContinuousMultilinearMap.curry0_apply]
  exact congrArg p (Subsingleton.elim _ _)

lemma diag_succ (p : Scalar E (n+1)) (z : E × ℝ) : diag (p.curryLeft z) z = diag p z := by
  exact congrArg p (Fin.cons_self_tail (fun _ => z))

lemma eval_succ (e : V) (p : Scalar E (n+1)) (x : E) (T : V →L[ℝ] V) :
    eval e p x T = eval e (p.curryLeft (x,0)) x T + T (eval e (p.curryLeft (0,1)) x T) :=
  lift_succ e p (fun _ => (x,T))

lemma eigen {L : V →L[ℝ] ℝ} (he : L e = 1) (h : ∀ z, L (T z) = y * L z)
    (p : Scalar E n) (x : E) :
    L (eval e p x T) = diag p (x,y) := by
  induction n with
  | zero =>
    rw [diag_zero,eval,lift_zero,map_smul,he,smul_eq_mul,mul_one]
  | succ n ih =>
    rw [eval_succ,map_add,h,ih,ih,← diag_succ p (x,y)]
    have hxy : p.curryLeft (x,y) =
        p.curryLeft (x,0) + y • p.curryLeft (0,1) := by
      rw [← map_smul,← map_add]
      simp
    rw [hxy]
    rfl

lemma project {L : V →L[ℝ] W} (h : ∀ u v, L u = L v → L (T u) = L (S v))
    (e : V) (p : Scalar E n) (x : E) :
    L (eval e p x T) = L (eval e p x S) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [eval_succ,eval_succ e p x S,map_add,map_add]
    exact congrArg₂ (· + ·) (ih _) (h _ _ (ih _))

lemma axis (e : V) (p : Scalar E n) (T : V →L[ℝ] V) :
    eval e p 0 T = diag p (0,1) • (T^n) e := by
  induction n with
  | zero => rw [eval,lift_zero,pow_zero,one_apply_eq_self,diag_zero]
  | succ n ih =>
    rw [eval_succ,ih,ih,← diag_succ p (0,1),pow_succ',mul_apply_eq_comp]
    have he : diag (p.curryLeft (0,0)) (0,1) = 0 := by
      rw [show ((0:E),(0:ℝ)) = 0 from rfl,map_zero]
      rfl
    rw [he,zero_smul,zero_add,map_smul]

def series (e : V) (p : FormalMultilinearSeries ℝ (E × ℝ) ℝ) :
    FormalMultilinearSeries ℝ (Arg E V) V :=
  fun n => (lift e n (p n)).mkContinuous _ (lift_bound e (p n))

lemma radius_pos (e : V) {p : FormalMultilinearSeries ℝ (E × ℝ) ℝ} (h : 0 < p.radius) :
    0 < (series e p).radius := by
  obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  obtain ⟨C,hC,hp⟩ := p.norm_mul_pow_le_of_lt_radius hr'
  have h₀ : 0 < r := ENNReal.coe_pos.mp hr
  have hh : 0 < (↑(r/2 : ℝ≥0) : ENNReal) := ENNReal.coe_pos.mpr (by positivity)
  apply hh.trans_le
  apply (series e p).le_radius_of_bound (‖e‖*C)
  intro n
  have ha := (lift e n (p n)).mkContinuous_norm_le (by positivity) (lift_bound e (p n))
  calc
    _ ≤ (2^n*‖e‖*‖p n‖) * (↑(r/2 : ℝ≥0) : ℝ)^n :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    _ = ‖e‖ * (‖p n‖ * (r:ℝ)^n) := by
      rw [NNReal.coe_div,NNReal.coe_ofNat]
      rw [mul_assoc (2^n),mul_comm (2^n),mul_assoc,← mul_pow,mul_div_cancel₀ _ (two_ne_zero' ℝ),
        mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hp n) (norm_nonneg _)

end OperatorLift
end STLC3
