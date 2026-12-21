/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TurnProject
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Turn
variable {F : Frame} {n : Axis} {L : Projector} {H : EndPlane}
    {x y : Plane} {u v : State} {s b : ℝ}

lemma det_cont : Continuous (fun x : Plane × Plane => det x.1 x.2) := by
  unfold det
  fun_prop

lemma jac_cont : Continuous jac :=
  det_cont.comp ((continuous_id.clm_apply (continuous_const (y := basis 0))).prodMk
    (continuous_id.clm_apply (continuous_const (y := basis 1))))

lemma restrict_cont (F : Frame) :
    Continuous (fun p : Axis × Projector => restrict F p.1 p.2) :=
  continuous_snd.clm_comp (continuous_const.sub
    (continuous_const.clm_comp (continuous_fst.clm_comp continuous_const)))

def overhead (F : Frame) (n : Axis) (L : Projector) :=
  ‖restrict F n L‖ * ‖L (F.point 0 1)‖

lemma overhead_cont (F : Frame) :
    Continuous (fun p : Axis × Projector => overhead F p.1 p.2) :=
  (restrict_cont F).norm.mul (continuous_snd.clm_apply continuous_const).norm

/-- A relative error smaller than half the modulus of the reference
Jacobian preserves the required orientation. -/
def Orients (a x y : ℝ) := 0 < a*x*y ∧ |a| * |x| ≤ 2*|y|

lemma orients {a x y : ℝ} (ha : a ≠ 0) (hx : x ≠ 0)
    (he : |y-a*x| ≤ |a|/2*|x|) : Orients a x y := by
  have ht : |y-a*x| ≤ |a*x|/2 := by rw [abs_mul]; linarith
  rw [Orients,← abs_mul]
  rcases lt_or_gt_of_ne (mul_ne_zero ha hx) with h|h
  · rw [abs_of_neg h] at ht ⊢
    have hy : y < 0 := by linarith [le_abs_self (y-a*x)]
    rw [abs_of_neg hy]
    exact ⟨mul_pos_of_neg_of_neg h hy,by linarith [le_abs_self (y-a*x)]⟩
  rw [abs_of_pos h] at ht ⊢
  have hy : 0 < y := by linarith [neg_le_abs (y-a*x)]
  rw [abs_of_pos hy]
  exact ⟨mul_pos h hy,by linarith [neg_le_abs (y-a*x)]⟩

lemma det_error (hn : n (F.point 0 1) = 1) (L : Projector) (u v : State) :
    |det (L u) (L v) - jac (restrict F n L) * det (F.P u) (F.P v)| ≤
      overhead F n L * cost F n u v := by
  rw [project_det hn,add_assoc,add_sub_cancel_left,overhead,cost,mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    have hm := mul_le_mul_of_nonneg_left ((det_le (restrict F n L (F.P u)) (L (F.point 0 1))).trans
      (mul_le_mul_of_nonneg_right ((restrict F n L).le_opNorm (F.P u)) (norm_nonneg _)))
      (abs_nonneg (n v))
    exact hm.trans_eq (by ring)
  rw [abs_mul]
  have hm := mul_le_mul_of_nonneg_left ((det_le (L (F.point 0 1)) (restrict F n L (F.P v))).trans
    (mul_le_mul_of_nonneg_left ((restrict F n L).le_opNorm (F.P v)) (norm_nonneg _)))
    (abs_nonneg (n u))
  exact hm.trans_eq (by ring)

lemma project_bound {a : ℝ} (hn : n (F.point 0 1) = 1) (ha : a ≠ 0)
    (hx : det (F.P u) (F.P v) ≠ 0)
    (he : overhead F n L * cost F n u v ≤ |a|/4 * |det (F.P u) (F.P v)|)
    (hj : |jac (restrict F n L) - a| ≤ |a|/4) :
    Orients a (det (F.P u) (F.P v)) (det (L u) (L v)) := by
  apply orients ha hx
  apply (abs_sub_le _ (jac (restrict F n L) * det (F.P u) (F.P v)) _).trans
  rw [← sub_mul,abs_mul]
  linarith only [(det_error hn L u v).trans he,
    mul_le_mul_of_nonneg_right hj (abs_nonneg (det (F.P u) (F.P v)))]

end Turn
end STLC3
