/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StripUnits
public import STLC3.SlotAdmits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation SecondOrder Sheet

namespace Slot
variable {B : Slot} {u t : ℝ → ℝ} {W : Field} {s v : ℝ} {k : ℕ}

variable {κ : Type} {n : ℕ} {Y : κ → Field} {d : κ → ℝ → ℝ}
    {z : Domain} {a b f : Domain → ℝ}

structure Parameters (B : Slot) : Prop where
  linear : one.Tuple (fun s => (B.L s).toContinuousLinearMap)
  inverse : one.Tuple (fun s => (B.L s).symm.toContinuousLinearMap)
  d : one.known B.d
  r : one.known B.r
  c : one.known B.c
  w : one.known B.w
  σ : one.known B.σ
  ξ : one.known B.ξ

structure Data (B : Slot) : Prop extends B.Parameters where
  state : ∀ v ∈ Icc (0:ℝ) 1, AnalyticAt ℝ B.A.q (0,v)
  dual : ∀ v ∈ Icc (0:ℝ) 1, AnalyticAt ℝ B.A.p (0,v)
  zero : ∀ v ∈ Icc (0:ℝ) 1, B.A.q (0,v) = 0
  ref : AnalyticAt ℝ B.E 0
  vel : AnalyticAt ℝ B.V 0
  time : one.known B.A.τ

lemma Parameters.data (h : B.Parameters) (g : B.Regular u) : B.Data :=
  ⟨h,g.state,g.dual,g.zero,g.ref,g.vel,g.time⟩

namespace Data
variable (h : B.Data)
include h

lemma span : one.known B.span := one.div h.time h.d

lemma weight : one.known B.weight := one.mul identity h.w

lemma derivative (ha : OnStrip a) : OnStrip (B.slope a) :=
  ha.deriv.div (OnStrip.parameter h.span)

lemma vector (hw : AnalyticAt ℝ W 0) : OnStrip (fun z => W (B.A.q z)) :=
  OnStrip.analytic fun v hv => hw.comp_of_eq (h.state v hv) (h.zero v hv)

lemma value (ht : one.known t) (hw : AnalyticAt ℝ W 0) :
    OnStrip (fun z => (B.reading W t z).v) := by
  apply ((OnStrip.parameter ht).smul ((OnStrip.tuple h.linear).clm (h.vector hw))).congr
  exact Eventually.of_forall fun _ _ _ => Eventually.of_forall fun _ => (units_at ..).symm

lemma jacobian (ht : one.known t) (hw : AnalyticAt ℝ W 0) :
    OnStrip (fun z => (B.reading W t z).D) := by
  have hd : OnStrip (fun z => fderiv ℝ W (B.A.q z)) :=
    OnStrip.analytic fun v hv => hw.fderiv.comp_of_eq (h.state v hv) (h.zero v hv)
  apply ((OnStrip.parameter ht).smul
    ((OnStrip.tuple h.linear).clm_comp (hd.clm_comp (OnStrip.tuple h.inverse)))).congr
  apply OnStrip.near
  intro v hv
  have he := (h.state v hv).continuousAt.tendsto
  rw [h.zero v hv] at he
  exact (he.eventually hw.eventually_analyticAt).mono fun _ hx => (units_D hx _ _).symm

lemma p : OnStrip (fun z => (B.point z).p) :=
  (OnStrip.parameter h.c).smul ((OnStrip.analytic h.dual).clm_comp (OnStrip.tuple h.inverse))

lemma dp : OnStrip (fun z => (B.point z).dp) := by
  have he : OnStrip (fun z => fderiv ℝ B.A.p z) :=
    OnStrip.analytic fun v hv => (h.dual v hv).fderiv
  have hd : OnStrip (fun z => delta B.A.p (B.weight z.1) z) :=
    he.clm ((OnStrip.parameter h.weight).linear (ContinuousLinearMap.inl ℝ ℝ ℝ))
  apply ((OnStrip.parameter h.c).smul (hd.clm_comp (OnStrip.tuple h.inverse))).congr
  apply OnStrip.near
  exact fun v hv => (h.dual v hv).eventually_analyticAt.mono fun _ hy =>
    (linear_delta hy _ _ _ _).symm

lemma J : OnStrip (fun z => (B.point z).J) := by
  have hd : OnStrip (delta B.A.q 1) :=
    OnStrip.analytic fun v hv => analytic_eval (h.state v hv).fderiv analyticAt_const
  apply ((OnStrip.parameter h.weight).smul ((OnStrip.tuple h.linear).clm hd)).congr
  apply OnStrip.near
  exact fun v hv => (h.state v hv).eventually_analyticAt.mono fun _ hy =>
    (linear_tangent hy _ _ _ _).symm

lemma E : OnStrip (fun z => (B.point z).E.v) := h.value h.r h.ref
lemma D : OnStrip (fun z => (B.point z).E.D) := h.jacobian h.r h.ref
lemma P : OnStrip B.P := h.p.clm h.E
lemma vertical : OnStrip (fun z => (B.point z).z) := h.p.clm (OnStrip.const _)
lemma U : OnStrip (fun z => (B.point z).U) :=
  h.E.sub ((h.P.div h.vertical).smul (OnStrip.const _))

end Data
end Slot
end Transport
end STLC3
