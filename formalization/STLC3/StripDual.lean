/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotStrip
public import STLC3.SuffixHessian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K) (j : Fin n)

open Visit


def rest (z : ℝ × ℝ) := f.dur z.1 - spent j (f.dur z.1) z.2

def stripData (z : ℝ × ℝ) := (f.rest j z,f.strip j z)

/-- The unscaled dual along an open extension of a whole vertex segment. -/
def stripDual (z : ℝ × ℝ) : Axis :=
  (f.covector z.1).comp ((fderiv ℝ (flow i X) (f.stripData j z)).comp
    (ContinuousLinearMap.inr ℝ (Times n) State))

lemma rest_analytic : AnalyticAt ℝ (f.rest j) 0 :=
  (f.dur_analytic.comp_of_eq (analytic_fst _) rfl).sub
    ((analytic_fst _).comp (f.strip_params j))

lemma rest_zero : f.rest j 0 = 0 := by simp [rest,spent,f.dur_zero]

lemma rest_head (z : ℝ × ℝ) (k : Fin n) (hk : k < j) : f.rest j z k = 0 := by
  simp [rest,spent_eq,hk]

lemma rest_deriv (s r : ℝ) :
    HasDerivAt (fun t => f.rest j (s,t)) (-unit j) r := by
  have ht := (hasDerivAt_id' r).smul_const (unit j)
  simpa only [one_smul] using! ((ht.const_add (Times.first j.val (f.dur s))).const_sub (f.dur s))

lemma data_analytic : AnalyticAt ℝ (f.stripData j) 0 :=
  (f.rest_analytic j).prod (f.strip_analytic j)

lemma data_zero : f.stripData j 0 = 0 := Prod.ext (f.rest_zero j) (f.strip_zero j)

lemma dual_analytic : AnalyticAt ℝ (f.stripDual j) 0 := by
  let R := (ContinuousLinearMap.compL ℝ State (Times n × State) State).flip
    (ContinuousLinearMap.inr ℝ (Times n) State)
  have hh := (R.analyticAt _).comp ((flow_analytic i X).fderiv.comp_of_eq
    (f.data_analytic j) (f.data_zero j))
  exact ((ContinuousLinearMap.compL ℝ State State ℝ).analyticAt_bilinear _).comp
    ((f.covector_analytic.comp_of_eq (analytic_fst _) rfl).prod hh)

lemma dual_zero : f.stripDual j 0 = f.covector 0 := by
  apply ContinuousLinearMap.ext
  intro v
  have hi := (push_id i X (fun _ => v)).self_of_nhds
  simp only [push,show ((0:Times n),(0:State)) = 0 from rfl,undo_zero] at hi
  rw [stripDual,f.data_zero]
  exact congrArg (f.covector 0) hi

theorem adjoint_eq :
    ∀ᶠ z in 𝓝 (0:ℝ × ℝ), HasDerivAt (fun t => f.stripDual j (z.1,t))
      (-((f.stripDual j z).comp (fderiv ℝ (X.vertex (i j)) (f.strip j z)))) z.2 := by
  have ht := (f.data_analytic j).continuousAt.tendsto
  rw [f.data_zero] at ht
  filter_upwards [ht.eventually (suffix_hessian i X j),
    ht.eventually (flow_analytic i X).eventually_analyticAt,
    f.strip_velocity j] with z he ha hd
  have hh := ha.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt z.2
    ((f.rest_deriv j z.1 z.2).prodMk hd)
  have hk := hh.clm_comp (hasDerivAt_const z.2 (ContinuousLinearMap.inr ℝ (Times n) State))
  convert! (hasDerivAt_const z.2 (f.covector z.1)).clm_comp hk using 1
  apply ContinuousLinearMap.ext
  intro v
  specialize he (f.rest_head j z) v
  simp only [stripDual,neg_apply,ContinuousLinearMap.comp_apply,add_apply,
    ContinuousLinearMap.inr_apply,zero_apply,map_zero,zero_add,add_zero]
  rw [show (f.stripData j z).2 = f.strip j z from rfl] at he
  rw [he,map_neg]

end Hierarchy.Family
end STLC3
