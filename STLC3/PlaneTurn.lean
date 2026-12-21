/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ArcNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Turn
variable {k : ℕ} {x y : Plane} {a : ℝ} {f g : ℝ → Plane} {u v : Plane}

/-- Oriented area, with the tangent in the first column. -/
def det (x y : Plane) := x 0 * y 1 - x 1 * y 0
def dot (x y : Plane) := x 0 * y 0 + x 1 * y 1

lemma sq (x : Plane) : ‖x‖^2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs]

lemma lagrange (x y : Plane) :
    (‖x‖ * ‖y‖)^2 = det x y ^ 2 + dot x y ^ 2 := by
  rw [mul_pow,sq,sq,det,dot]
  ring

lemma det_le (x y : Plane) : |det x y| ≤ ‖x‖ * ‖y‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [lagrange,sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma det_sub (x y z : Plane) : det x (y-z) = det x y - det x z := by
  simp only [det,PiLp.sub_apply]
  ring

lemma det_swap (x y : Plane) : det y x = -det x y := by unfold det; ring
lemma det_self (x : Plane) : det x x = 0 := by simp [det,mul_comm]

lemma det_mul (x y : Plane) (a : ℝ) : det x (a • y) = a * det x y := by
  simp only [det,PiLp.smul_apply,smul_eq_mul]
  ring

lemma scaled (x y : Plane) (a : ℝ) : dot (a • x) (a • y) = a^2 * dot x y := by
  simp only [dot,PiLp.smul_apply,smul_eq_mul]
  ring

lemma dot_sub (x y : Plane) (a : ℝ) : dot x (y-a • x) = dot x y - a * ‖x‖^2 := by
  rw [sq]
  simp only [dot,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  ring

lemma coord (h : AnalyticAt ℝ f 0) (j : Fin 2) : AnalyticAt ℝ (fun t => f t j) 0 :=
  ((EuclideanSpace.proj j : Plane →L[ℝ] ℝ).analyticAt _).comp h

lemma det_analytic (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    AnalyticAt ℝ (fun s => det (f s) (g s)) 0 :=
  ((coord hf 0).fun_mul (coord hg 1)).fun_sub ((coord hf 1).fun_mul (coord hg 0))

lemma dot_analytic (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    AnalyticAt ℝ (fun s => dot (f s) (g s)) 0 :=
  ((coord hf 0).fun_mul (coord hg 0)).fun_add ((coord hf 1).fun_mul (coord hg 1))

/-- Analytic orthogonal elimination after division by the common scale.
The second leading coefficient can be zero. -/
theorem orthogonal (hf : Leading k f u) (hu : u ≠ 0) (hg : Leading k g v) :
    ∃ b : ℝ → ℝ, AnalyticAt ℝ b 0 ∧ ∀ᶠ s in 𝓝 (0:ℝ),
      dot (f s) (g s-b s • f s) = 0 ∧
      ‖f s‖ * ‖g s-b s • f s‖ = |det (f s) (g s)| := by
  obtain ⟨p,hp,rfl,h₁⟩ := hf
  obtain ⟨q,hq,_,h₂⟩ := hg
  let b := fun s => dot (p s) (q s) / ‖p s‖^2
  refine ⟨b,(dot_analytic hp hq).fun_div (analytic_sqnorm hp) (by positivity),?_⟩
  filter_upwards [h₁,h₂,hp.continuousAt.eventually_ne hu] with s hs ht hn
  have he : dot (f s) (g s-b s • f s) = 0 := by
    rw [dot_sub,hs,ht,scaled,norm_smul,mul_pow,mul_left_comm (b s),
      show b s * ‖p s‖ ^ 2 = _ from div_mul_cancel₀ (dot (p s) (q s)) (by positivity),
      Real.norm_eq_abs,sq_abs,sub_self]
  refine ⟨he,(sq_eq_sq₀ (by positivity) (abs_nonneg _)).mp ?_⟩
  rw [lagrange,he,det_sub,det_mul,det_self,mul_zero,sub_zero,sq_abs]
  ring

end Turn
end STLC3
