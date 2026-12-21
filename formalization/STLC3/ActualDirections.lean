/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaledDirections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport.Sheet
open FastSector MonotoneChart Scale Tame.Preparation
variable {A B : Sheet} {F : Frame} {z : Domain} {r : ℝ} {w : PlaneWeight} {t L : ℕ}
open Taylor PlaneWeight
variable {m : ℕ} {X₀ : System m} {H₀ : Fan F X₀} {V : View H₀} {C : Lens V}
    {i : Label m} {s : ℝ}
open Tame.OnStrip

lemma field_d (ha : AnalyticAt ℝ (C.vector i) ((Box.axes F).symm (A.q z))) (v : Space) :
    fderiv ℝ (C.field i) (A.q z) (Box.axes F v) =
      Box.axes F (fderiv ℝ (C.vector i) (A.loc F z) v) := by
  have hd := ((Box.axes F).hasFDerivAt.comp _
    (ha.differentiableAt.hasFDerivAt.comp _ (Box.axes F).symm.hasFDerivAt))
  have he := DFunLike.congr_fun hd.fderiv (Box.axes F v)
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] at he
  exact he

lemma Solves.loc (h : A.Solves (C.field i) z) :
    fractionDr (A.loc F) z = A.τ z.1 • C.vector i (A.loc F z) := by
  have hd := DFunLike.congr_fun (((Box.axes F).symm.hasFDerivAt.comp _
    h.state.differentiableAt.hasFDerivAt).fderiv) (0,1)
  rw [ContinuousLinearMap.comp_apply,h.ode.self_of_nhds,map_smul] at hd
  simpa only [fractionDr,Sheet.loc,velocity,Lens.field,Function.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using! hd

lemma Solves.row (h : A.Solves (C.field i) z)
    (ha : AnalyticAt ℝ (C.vector i) (A.loc F z)) (v : Space) :
    fractionDr A.p z (Box.axes F v) =
      -(A.τ z.1 * A.p z (Box.axes F (fderiv ℝ (C.vector i) (A.loc F z) v))) := by
  rw [fractionDr,h.adj.self_of_nhds,adjoint,smul_apply,
    neg_apply,ContinuousLinearMap.comp_apply,field_d ha,smul_eq_mul,mul_neg]

end Transport.Sheet

end STLC3
