/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SharedAxis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

variable {L : Axis}

namespace Transit
variable (D : Transit X L i)

abbrev Param := State × ℝ

def back (z : Param) := (D.flow z,-z.2)

@[simp] lemma back_zero : D.back 0 = 0 := by
  unfold back
  rw [D.origin,show (0:Param).2 = 0 from rfl,neg_zero]
  rfl

lemma back_analytic : AnalyticAt ℝ D.back 0 :=
  D.analytic_flow.prod (analytic_snd _).fun_neg

lemma back_limit : Tendsto D.back (𝓝 0) (𝓝 0) := by
  simpa using D.back_analytic.continuousAt.tendsto

lemma back_back : ∀ᶠ z in 𝓝 0, D.back (D.back z) = z := by
  filter_upwards [D.inverse] with z h
  simp [back,h]

def push (z : Param) : State →L[ℝ] State :=
  (fderiv ℝ D.flow z).comp (ContinuousLinearMap.inl ℝ State ℝ)

lemma push_eq (z : Param) (v : State) : D.push z v = fderiv ℝ D.flow z (v,0) := rfl

lemma push_deriv : ∀ᶠ z in 𝓝 (0:Param),
    HasFDerivAt (fun q => D.flow (q,z.2)) (D.push z) z.1 := by
  filter_upwards [D.analytic_flow.eventually_analyticAt] with z ha
  exact ha.differentiableAt.hasFDerivAt.comp (f := fun q => (q,z.2)) z.1
    ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))

lemma push_zero : ∀ᶠ q in 𝓝 0, ∀ v : State, D.push (q,0) v = v := by
  filter_upwards [Division.slice D.push_deriv,D.flow_zero.eventually_nhds] with q ha he v
  exact DFunLike.congr_fun
    (ha.self_of_nhds.unique ((hasFDerivAt_id _).congr_of_eventuallyEq he)) v

lemma push_back : ∀ᶠ z in 𝓝 0, ∀ v : State, D.push (D.back z) (D.push z v) = v := by
  filter_upwards [D.inverse.eventually_nhds,D.push_deriv,D.back_limit.eventually D.push_deriv]
    with z he ha hb v
  have ht : Tendsto (fun q => (q,z.2)) (𝓝 z.1) (𝓝 z) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have hh := hb.comp (f := fun q => D.flow (q,z.2)) z.1 ha
  exact DFunLike.congr_fun (hh.unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq (ht.eventually he))) v

lemma back_push : ∀ᶠ z in 𝓝 0, ∀ v : State, D.push z (D.push (D.back z) v) = v := by
  filter_upwards [D.back_limit.eventually D.push_back,D.back_back] with z hh he v
  rw [he] at hh
  exact hh v

lemma push_axis : ∀ᶠ z in 𝓝 0, ∀ v : State, L (D.push z v) = L v := by
  filter_upwards [D.shift.eventually_nhds,D.push_deriv] with z he ha v
  have ht : Tendsto (fun q => (q,z.2)) (𝓝 z.1) (𝓝 z) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have hh := L.hasFDerivAt.comp z.1 ha
  exact DFunLike.congr_fun (hh.unique
    ((L.hasFDerivAt.add_const z.2).congr_of_eventuallyEq (ht.eventually he))) v

lemma push_time : ∀ᶠ z in 𝓝 0, fderiv ℝ D.flow z (0,1) = eastField X L i (D.flow z) := by
  filter_upwards [D.analytic_flow.eventually_analyticAt,D.along] with z ha hd
  exact (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun t => (z.1,t))
    z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' _))).unique hd


end Transit

end Cut
end System
end STLC3
