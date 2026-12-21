/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotSweep
public import STLC3.FollowCoefficient
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Turn
variable {F : Frame} {x y u v w : State} {s t : ℝ} {p : Axis}


def coord (F : Frame) (i : Fin 2) : Axis := (EuclideanSpace.proj i).comp F.P

def area (F : Frame) (x : State) : Axis :=
  (F.P x 0) • coord F 1 - (F.P x 1) • coord F 0

def row (F : Frame) (x y : State) : Axis := (area F x y)⁻¹ • area F x

lemma area_eq (F : Frame) (x y : State) : area F x y = det (F.P x) (F.P y) := rfl

lemma area_swap (F : Frame) (x y : State) : area F y x = -area F x y := det_swap _ _

@[simp] lemma area_self (F : Frame) (x : State) : area F x x = 0 := det_self _

lemma area_scale (F : Frame) (x y : State) (s : ℝ) :
    area F (s • x) y = s*area F x y := by
  rw [area_swap,map_smul,smul_eq_mul,area_swap F x y,mul_neg,neg_neg]

lemma area_ne (h : area F x y ≠ 0) : area F y x ≠ 0 := by rwa [area_swap,neg_ne_zero]

lemma row_eq (F : Frame) (x y v : State) : row F x y v = area F x v / area F x y := by
  simp [row,div_eq_inv_mul]

@[simp] lemma row_zero (F : Frame) (x y : State) : row F x y x = 0 := by simp [row_eq]
@[simp] lemma row_vertical (F : Frame) (x y : State) : row F x y (F.point 0 1) = 0 := by
  simp [row_eq,area_eq,det]

lemma row_one (h : area F x y ≠ 0) : row F x y y = 1 := by rw [row_eq,div_self h]

lemma det_rebuild (a b c : Plane) :
    det a b • c = det a c • b - det b c • a := by
  ext i
  fin_cases i <;> simp only [det,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul] <;> ring!

lemma horizontal (h : area F x y ≠ 0) (v : State) :
    F.P v = row F x y v • F.P y + row F y x v • F.P x := by
  apply smul_right_injective _ h
  dsimp only
  rw [smul_add,smul_smul,smul_smul,row_eq,row_eq,area_swap F x y,div_neg,
    mul_div_cancel₀ _ h,mul_neg,mul_div_cancel₀ _ h,neg_smul,← sub_eq_add_neg]
  exact det_rebuild _ _ _

lemma row_separate (h : area F x y ≠ 0) (hp : p (F.point 0 1) ≠ 0) (v : State)
    (ha : row F x y v = 0) (hb : row F y x v = 0) (hv : p v = 0) : v = 0 := by
  have he := horizontal h v
  rw [ha,hb,zero_smul,zero_smul,zero_add] at he
  have hh : v = F.Z v • F.point 0 1 := by
    conv_lhs => rw [← F.point_coord v,he]
    rw [Frame.point,Frame.point,← map_smul]
    simp
  have hz := congrArg p hh
  rw [hv,map_smul,smul_eq_mul] at hz
  rw [hh,(mul_eq_zero.mp hz.symm).resolve_right hp,zero_smul]

lemma row_norm (F : Frame) (x y : State) :
    ‖row F x y‖ ≤ |(area F x y)⁻¹| * (‖F.P x‖ * ‖F.P‖) := by
  rw [row,norm_smul,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    fun v => ?_) (abs_nonneg _)
  rw [area_eq,Real.norm_eq_abs,mul_assoc]
  exact (det_le _ _).trans (mul_le_mul_of_nonneg_left (F.P.le_opNorm v) (norm_nonneg _))

lemma row_analytic {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f g : G → State} {z : G} (hf : AnalyticAt ℝ f z) (hg : AnalyticAt ℝ g z)
    (hn : area F (f z) (g z) ≠ 0) : AnalyticAt ℝ (fun y => row F (f y) (g y)) z := by
  have ha : AnalyticAt ℝ (fun y => area F (f y)) z :=
    ((((coord F 0).analyticAt _).comp hf).fun_smul analyticAt_const).fun_sub
      ((((coord F 1).analyticAt _).comp hf).fun_smul analyticAt_const)
  exact ((analytic_eval ha hg).inv hn).fun_smul ha

end Transport
end STLC3
