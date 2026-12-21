/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TransverseRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open SecondOrder

namespace Sheet
variable {A : Sheet} {V E W : Field} {z : Domain} {w s r : ℝ} {e : State}
    {π ψ : Domain → Axis}

variable {u : ℝ → ℝ}

variable {F : Frame}


def firstRow (A : Sheet) (F : Frame) (E : Field) (w : ℝ) (z : Domain) :=
  row F (delta A.q w z) (E (A.q z))

def secondRow (A : Sheet) (F : Frame) (E : Field) (w : ℝ) (z : Domain) :=
  row F (E (A.q z)) (delta A.q w z)

def based (A : Sheet) (F : Frame) (E : Field) (w : ℝ) :=
  A.point E (F.point 0 1) (A.firstRow F E w) (A.secondRow F E w) w

def coefficient (A : Sheet) (F : Frame) (E W : Field) (w : ℝ) (z : Domain) :=
  A.firstRow F E w z (W (A.q z))

structure Independent (A : Sheet) (F : Frame) (E : Field) (w : ℝ) (z : Domain) : Prop where
  state : AnalyticAt ℝ A.q z
  dual : AnalyticAt ℝ A.p z
  field : AnalyticAt ℝ E (A.q z)
  vertical : A.p z (F.point 0 1) ≠ 0
  area_ne : area F (delta A.q w z) (E (A.q z)) ≠ 0

namespace Independent
variable (h : A.Independent F E w z)
include h

lemma tangent : AnalyticAt ℝ (delta A.q w) z := analytic_eval h.state.fderiv analyticAt_const

lemma near : ∀ᶠ y in 𝓝 z, A.Independent F E w y := by
  have hp := (analytic_eval h.dual (analyticAt_const (v := F.point 0 1))).continuousAt
  have hh := (Turn.det_family ((F.P.analyticAt _).comp h.tangent)
    ((F.P.analyticAt _).comp (h.field.comp h.state))).continuousAt
  filter_upwards [h.state.eventually_analyticAt,h.dual.eventually_analyticAt,
    h.state.continuousAt.tendsto.eventually h.field.eventually_analyticAt,
    hp.eventually_ne h.vertical,hh.eventually_ne h.area_ne] with y ha hb hc hd he
  exact ⟨ha,hb,hc,hd,he⟩

lemma valid : (A.based F E w z).Valid :=
  ⟨h.vertical,row_one h.area_ne,row_zero ..,row_zero ..,
    row_one (Transport.area_ne h.area_ne),row_vertical ..,row_vertical ..,
    row_separate h.area_ne h.vertical⟩

lemma first : AnalyticAt ℝ (A.firstRow F E w) z :=
  row_analytic h.tangent (h.field.comp h.state) h.area_ne

lemma second : AnalyticAt ℝ (A.secondRow F E w) z :=
  row_analytic (h.field.comp h.state) h.tangent (Transport.area_ne h.area_ne)

lemma along (g : A.Solves V z) :
    Point.Along (fun t => A.based F E w (axisTime z A.τ t))
      (fun t => jet V (A.q (axisTime z A.τ t))) 0 (logRate A.τ z w)
        (hessian E (A.q z)) (hessian V (A.q z)) :=
  g.along h.field (h.near.mono fun _ hy => hy.valid) h.first.differentiableAt h.second.differentiableAt

omit h in
lemma selected (ht : A.Independent F E w (path u s)) (g : A.Solves V (path u s))
    (hu : DifferentiableAt ℝ u s) (hw : AnalyticAt ℝ W (A.q (path u s))) :
    HasDerivAt (fun t => A.coefficient F E W w (follow u s w t))
      ((A.based F E w (path u s)).da (jet W (A.q (path u s)))
        ((A.based F E w (path u s)).J + A.offset u s w • V (A.q (path u s)))
        (deriv (fun t => delta A.q w (follow u s w t)) 0)) 0 :=
  g.follow_coefficient hu ht.field hw (ht.near.mono fun _ hy => hy.valid)
    ht.first.differentiableAt ht.second.differentiableAt

end Independent
end Sheet
end Transport
end STLC3
