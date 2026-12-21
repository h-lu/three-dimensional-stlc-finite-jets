/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LeadingPrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace FastSector
open MonotoneChart Turn Crossing
variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
    {u v w : Plane} {q : State} {p r : State → ℝ} {c : ℝ}

variable {U V : Direction F X} {a b : FastLabel F X}

namespace Box
variable (D : Box U a)
open Tame.Preparation Scale

variable (G : Box U b) {n : ℕ} {β : ℝ} {e : Space}


/-- Derivative of a scalar observable in a specified box direction,
evaluated on the reference axis. -/
def col (p : State → ℝ) (e : Space) (x : ℝ) :=
  gradient D.D.I (D.D.Y.read (D.D.core x)) (fderiv ℝ p (D.D.core x)) e

lemma col_an (hp : AnalyticAt ℝ p 0) (e : Space) : AnalyticAt ℝ (D.col p e) 0 := by
  have ht := D.D.Y.analytic.comp_of_eq D.D.core_analytic D.D.core_zero
  have hb := D.D.inv.regular.fderiv.comp_of_eq ht (by simp)
  change AnalyticAt ℝ (fun x => fderiv ℝ p (D.D.core x)
    (fderiv ℝ D.D.I (D.D.Y.read (D.D.core x)) e)) 0
  exact analytic_eval (hp.fderiv.comp_of_eq D.D.core_analytic D.D.core_zero)
    (analytic_eval hb analyticAt_const)

lemma section_y : D.D.L (F.horizontal U.W) = (0,1,0) := by
  rw [D.D.matrix,D.longitudinal,D.transverse,Direction.line,line_eq]
  simp [Turn.det_self]

lemma col_y (p : State → ℝ) : D.col p (0,1,0) 0 =
    fderiv ℝ p 0 (F.horizontal U.W) := by
  rw [col,gradient,D.D.core_zero,D.D.Y.zero,D.D.inv.differential.fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,← D.section_y,
    ContinuousLinearEquiv.symm_apply_apply]

lemma col_z (p : State → ℝ) : D.col p (0,0,1) 0 =
    fderiv ℝ p 0 (F.point 0 1) := by
  rw [col,gradient,D.D.core_zero,D.D.Y.zero,D.D.inv.differential.fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,← D.D.up,
    ContinuousLinearEquiv.symm_apply_apply]

lemma col_time (hp : AnalyticAt ℝ p 0) :
    ∀ᶠ x in 𝓝 0, D.col p (1,0,0) x = deriv (p ∘ D.D.core) x := by
  filter_upwards [D.D.core_rate hp,D.D.core_limit.eventually (D.D.coordinate_rate p),
    D.D.core_limit.eventually D.straight] with x ha hh he
  rw [he,one_mul] at ha hh
  exact hh.symm.trans ha

def factor (b : FastLabel F X) (x : ℝ) :=
  -(MonotoneChart.rate X b D.D.Y.T (D.D.core x))⁻¹

lemma factor_an (b : FastLabel F X) : AnalyticAt ℝ (D.factor b) 0 := by
  have hh := (rate_analytic X b D.D.Y.time).comp_of_eq D.D.core_analytic D.D.core_zero
  exact (hh.inv (by rw [Function.comp_apply,D.D.core_zero]; exact D.moving b)).neg

lemma factor_ne (b : FastLabel F X) : D.factor b 0 ≠ 0 := by
  rw [factor,D.D.core_zero]
  exact neg_ne_zero.mpr (inv_ne_zero (D.moving b))


lemma slope (hp : AnalyticAt ℝ p 0) (hi : Integral X b p) :
    ∀ᶠ x in 𝓝 0, deriv (p ∘ D.D.core) x = D.factor b x *
      (D.D.across (corner b) (x,0)*D.col p (0,1,0) x +
        D.D.climb (corner b) (x,0)*D.col p (0,0,1) x) := by
  have ht := (rate_analytic X b D.D.Y.time).continuousAt.eventually (eventually_ne_nhds (D.moving b))
  filter_upwards [D.col_time hp,D.D.core_limit.eventually ht,D.D.core_limit.eventually D.D.inv.pulls,
    D.D.core_limit.eventually (hi.stationary hp)] with x he hn hu hs
  have hh := hu (fderiv ℝ p (D.D.core x)) (X.vertex b (D.D.core x))
  rw [gradient_eval] at hh
  change rate X b p (D.D.core x) = rate X b D.D.Y.T (D.D.core x) * D.col p (1,0,0) x +
    D.D.across (corner b) (x,0)*D.col p (0,1,0) x +
    D.D.climb (corner b) (x,0)*D.col p (0,0,1) x at hh
  rw [hs,he,add_assoc] at hh
  rw [factor,neg_mul,← mul_neg,← eq_neg_of_add_eq_zero_left hh.symm,inv_mul_cancel_left₀ hn]

end Box
end FastSector
end STLC3
