/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MixedMotion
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
open SecondOrder

/-- Two-parameter family, with the second variable a fraction of
the duration. Both parameters have open extensions at a switch. -/
structure Sheet where
  q : Domain → State
  p : Domain → Axis
  τ : ℝ → ℝ

namespace Sheet
variable {A : Sheet} {V E W : Field} {z : Domain} {w s r : ℝ} {e : State}
    {π ψ : Domain → Axis}


def velocity (A : Sheet) (V : Field) (z : Domain) := V (A.q z)
def adjoint (A : Sheet) (V : Field) (z : Domain) := -((A.p z).comp (fderiv ℝ V (A.q z)))

def point (A : Sheet) (E : Field) (e : State) (π ψ : Domain → Axis) (w : ℝ)
    (z : Domain) : Point :=
  ⟨jet E (A.q z),delta A.q w z,e,A.p z,delta A.p w z,π z,ψ z⟩

structure Solves (A : Sheet) (V : Field) (z : Domain) : Prop where
  field : AnalyticAt ℝ V (A.q z)
  state : AnalyticAt ℝ A.q z
  dual : AnalyticAt ℝ A.p z
  time : AnalyticAt ℝ A.τ z.1
  duration : A.τ z.1 ≠ 0
  ode : ∀ᶠ y in 𝓝 z, fderiv ℝ A.q y (0,1) = A.τ y.1 • A.velocity V y
  adj : ∀ᶠ y in 𝓝 z, fderiv ℝ A.p y (0,1) = A.τ y.1 • A.adjoint V y

namespace Solves
variable (h : A.Solves V z)
include h

lemma near : ∀ᶠ y in 𝓝 z, A.Solves V y := by
  filter_upwards [h.state.continuousAt.tendsto.eventually h.field.eventually_analyticAt,
    h.state.eventually_analyticAt,h.dual.eventually_analyticAt,
    continuousAt_fst.tendsto.eventually h.time.eventually_analyticAt,
    continuousAt_fst.tendsto.eventually (h.time.continuousAt.eventually_ne h.duration),
    h.ode.eventually_nhds,h.adj.eventually_nhds] with y hy hq hp ht hn hf hg
  exact ⟨hy,hq,hp,ht,hn,hf,hg⟩

lemma q_rate : HasDerivAt (fun t => A.q (axisTime z A.τ t)) (V (A.q z)) 0 :=
  time_rate h.state h.ode.self_of_nhds h.duration

lemma p_rate : HasDerivAt (fun t => A.p (axisTime z A.τ t)) (A.adjoint V z) 0 :=
  time_rate h.dual h.adj.self_of_nhds h.duration

lemma tangent (w : ℝ) :
    HasDerivAt (fun t => delta A.q w (axisTime z A.τ t))
      (fderiv ℝ V (A.q z) (delta A.q w z) + logRate A.τ z w • V (A.q z)) 0 := by
  apply mixed h.state h.ode h.duration h.time
  exact h.field.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (param_rate h.state w) (by simp)

lemma dual_param (w : ℝ) :
    HasDerivAt (fun t => A.adjoint V (axisParam z w t))
      (-((delta A.p w z).comp (fderiv ℝ V (A.q z)) +
        (A.p z).comp (hessian V (A.q z) (delta A.q w z)))) 0 := by
  have hd := h.field.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (param_rate h.state w) (by simp)
  have hh := ((param_rate h.dual w).clm_comp hd).neg
  simp only [Function.comp_apply,param_zero] at hh
  exact hh

lemma dual_tangent (w : ℝ) :
    HasDerivAt (fun t => delta A.p w (axisTime z A.τ t))
      (-((delta A.p w z).comp (fderiv ℝ V (A.q z))) -
       (A.p z).comp (hessian V (A.q z) (delta A.q w z)) -
       logRate A.τ z w • (A.p z).comp (fderiv ℝ V (A.q z))) 0 := by
  convert! mixed h.dual h.adj h.duration h.time (h.dual_param w) using 1
  rw [adjoint,smul_neg]
  abel

lemma field_rate {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {E : State → G}
    (he : AnalyticAt ℝ E (A.q z)) :
    HasDerivAt (fun t => E (A.q (axisTime z A.τ t))) (fderiv ℝ E (A.q z) (V (A.q z))) 0 :=
  he.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h.q_rate (by simp)

end Solves
end Sheet
end Transport
end STLC3
