/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MotionSheet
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

namespace Sheet
variable {A : Sheet} {V E W : Field} {z : Domain} {w s r : ℝ} {e : State}
    {π ψ : Domain → Axis}

namespace Solves
variable (h : A.Solves V z)
include h


lemma along (he : AnalyticAt ℝ E (A.q z))
    (hv : ∀ᶠ y in 𝓝 z, (A.point E e π ψ w y).Valid)
    (hl : DifferentiableAt ℝ π z) (hr : DifferentiableAt ℝ ψ z) :
    Point.Along (fun t => A.point E e π ψ w (axisTime z A.τ t))
      (fun t => jet V (A.q (axisTime z A.τ t))) 0 (logRate A.τ z w)
        (hessian E (A.q z)) (hessian V (A.q z)) := by
  have ht : Tendsto (axisTime z A.τ) (𝓝 0) (𝓝 z) := along_tendsto z _
  have ha : DifferentiableAt ℝ (axisTime z A.τ) 0 :=
    (SecondOrder.along z _ 0).differentiableAt
  refine ⟨⟨ht.eventually hv,?_,?_,hasDerivAt_const _ _,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · rw [time_zero]
    exact h.field_rate he
  · rw [time_zero]
    exact h.tangent w
  · exact (show DifferentiableAt ℝ π (axisTime z A.τ 0) by rwa [time_zero]).comp 0 ha
  · exact (show DifferentiableAt ℝ ψ (axisTime z A.τ 0) by rwa [time_zero]).comp 0 ha
  · rw [time_zero]
    exact h.field_rate h.field
  · rw [time_zero]
    exact h.p_rate
  · rw [time_zero]
    exact h.dual_tangent w
  · rw [time_zero]
    exact h.field_rate he.fderiv
  · rw [time_zero]
    exact h.field_rate h.field.fderiv

lemma dotS (he : AnalyticAt ℝ E (A.q z))
    (hv : ∀ᶠ y in 𝓝 z, (A.point E e π ψ w y).Valid)
    (hl : DifferentiableAt ℝ π z) (hr : DifferentiableAt ℝ ψ z)
    (ha : (A.point E e π ψ w z).a (jet V (A.q z)) ≠ 0) :
    HasDerivAt (fun t => (A.point E e π ψ w (axisTime z A.τ t)).S (jet V (A.q (axisTime z A.τ t))))
      ((A.point E e π ψ w z).dotS (jet V (A.q z))
        (hessian E (A.q z)) (hessian V (A.q z)) (logRate A.τ z w)) 0 := by
  have hd := (h.along he hv hl hr).S_rate (by rw [time_zero]; exact ha)
  rw [time_zero] at hd
  exact hd

lemma pairing (hw : AnalyticAt ℝ W (A.q z)) :
    HasDerivAt (fun t => A.p (axisTime z A.τ t) (W (A.q (axisTime z A.τ t))))
      (A.p z (VectorField.lieBracket ℝ V W (A.q z))) 0 := by
  convert! h.p_rate.clm_apply (h.field_rate hw) using 1
  rw [time_zero,VectorField.lieBracket,adjoint,neg_apply,ContinuousLinearMap.comp_apply,map_sub]
  ring

end Solves
end Sheet
end Transport
end STLC3
