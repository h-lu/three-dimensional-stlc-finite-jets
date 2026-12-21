/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Turn
variable {m k : ℕ} {X : System m} {j : Label m} {F : Frame}
  {L : Axis} {Q : ℝ → State} {V : Field} {t : ℝ → ℝ}
  {u : State} {x y : Plane} {s : ℝ}

variable {v r : State} {n : Axis} {b : ℝ}

def cost (F : Frame) (n : Axis) (u v : State) :=
  ‖F.P u‖ * |n v| + |n u| * ‖F.P v‖

lemma det_scale (x y : Plane) (s : ℝ) : det (s • x) y = s * det x y := by
  rw [det_swap,det_mul,det_swap y x,mul_neg]

lemma perpend (h : dot y x = 0) : |det x y| = ‖x‖ * ‖y‖ := by
  rw [det_swap,abs_neg,mul_comm]
  apply (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,lagrange,h]
  ring

lemma cost_bound (hu : F.P u ≠ 0) (hv : F.P v ≠ 0)
    (ho : dot (F.P v) (F.P u) = 0) (hb : 0 < b)
    (h₁ : |n u| ≤ 3*b*‖F.P u‖) (h₂ : |n v| ≤ b*‖F.P v‖) :
    cost F n u v < 5*b*|det (F.P u) (F.P v)| := by
  rw [cost,perpend ho]
  have hp := mul_pos (mul_pos hb (norm_pos_iff.mpr hu)) (norm_pos_iff.mpr hv)
  linarith only [hp,mul_le_mul_of_nonneg_left h₂ (norm_nonneg (F.P u)),
    mul_le_mul_of_nonneg_right h₁ (norm_nonneg (F.P v))]

lemma cost_project (ht : n r = 0) (hs : u = r - s • v)
    (he : cost F n u v < b * |det (F.P u) (F.P v)|) :
    ‖F.P r‖ * -n v < b * |det (F.P r) (F.P v)| := by
  have hd : det (F.P u) (F.P v) = det (F.P r) (F.P v) := by
    rw [hs,map_sub,map_smul,det_swap,det_sub,det_mul,det_self,mul_zero,sub_zero,det_swap (F.P r),
      neg_neg]
  have hp : |n u| = |s| * |n v| := by
    rw [hs,map_sub,ht,map_smul,zero_sub,abs_neg,smul_eq_mul,abs_mul]
  have hl : ‖F.P r‖ ≤ ‖F.P u‖ + |s| * ‖F.P v‖ := by
    have hm := norm_add_le (F.P u) (s • F.P v)
    rw [norm_smul,Real.norm_eq_abs] at hm
    rw [← map_smul,← map_add,hs,sub_add_cancel] at hm
    rwa [hs]
  rw [cost,hp,hd] at he
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (neg_le_abs (n v)) (norm_nonneg _))
  linarith only [he,mul_le_mul_of_nonneg_right hl (abs_nonneg (n v))]

lemma cost_leading {g f : ℝ → State} {N : ℝ → Axis} (hf : Leading k f u)
    (hg : AnalyticAt ℝ g 0) (hn : AnalyticAt ℝ N 0)
    (hh : cost F (N 0) u (g 0) < b * |det (F.P u) (F.P (g 0))|) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), cost F (N s) (f s) (g s) < b * |det (F.P (f s)) (F.P (g s))| := by
  obtain ⟨p,hp,rfl,he⟩ := hf
  have h₁ : ContinuousAt (fun s => cost F (N s) (p s) (g s)) 0 :=
    (((F.P.analyticAt _).comp hp).continuousAt.norm.mul
      (analytic_eval hn hg).continuousAt.abs).add
    ((analytic_eval hn hp).continuousAt.abs.mul ((F.P.analyticAt _).comp hg).continuousAt.norm)
  have h₂ := (det_analytic ((F.P.analyticAt _).comp hp)
    ((F.P.analyticAt _).comp hg)).continuousAt.abs.const_mul b
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    (h₁.eventually_lt h₂ hh).filter_mono nhdsWithin_le_nhds] with s hs ht hb
  change 0 < s at ht
  rw [hs,cost,map_smul,map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_mul,det_scale,abs_mul]
  simp only [cost,Function.comp_apply] at hb
  linarith only [mul_lt_mul_of_pos_left hb (abs_pos.mpr (pow_ne_zero k ht.ne'))]

end Turn
end STLC3
