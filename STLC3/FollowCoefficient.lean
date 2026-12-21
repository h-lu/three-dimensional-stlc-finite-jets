/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SheetSelection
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

namespace Solves
variable (h : A.Solves V (path u s))
include h


lemma follow_field (hu : DifferentiableAt ℝ u s) (hw : AnalyticAt ℝ W (A.q (path u s))) :
    HasDerivAt (fun t => W (A.q (follow u s w t)))
      (fderiv ℝ W (A.q (path u s)) (A.moved E V e π ψ u s w).J) 0 :=
  hw.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (h.follow_q (E := E) (e := e) (π := π) (ψ := ψ) (w := w) hu) (by simp)

lemma change (hu : DifferentiableAt ℝ u s)
    (he : AnalyticAt ℝ E (A.q (path u s)))
    (hv : ∀ᶠ y in 𝓝 (path u s), (A.point E e π ψ w y).Valid)
    (hl : DifferentiableAt ℝ π (path u s)) (hr : DifferentiableAt ℝ ψ (path u s)) :
    Point.Change (fun t => A.point E e π ψ w (follow u s w t)) 0
      (A.moved E V e π ψ u s w).J
      (deriv (fun t => delta A.q w (follow u s w t)) 0) := by
  have ht := (follow_rate hu w).differentiableAt
  have ht' := ht.continuousAt.tendsto
  rw [follow_zero] at ht'
  refine ⟨ht'.eventually hv,?_,?_,hasDerivAt_const _ _,?_,?_⟩
  · rw [follow_zero]
    exact h.follow_field hu he
  · have ha : AnalyticAt ℝ (delta A.q w) (follow u s w 0) := by
      rw [follow_zero]
      exact analytic_eval h.state.fderiv analyticAt_const
    exact (ha.differentiableAt.comp 0 ht).hasDerivAt
  · exact (show DifferentiableAt ℝ π (follow u s w 0) by rwa [follow_zero]).comp 0 ht
  exact (show DifferentiableAt ℝ ψ (follow u s w 0) by rwa [follow_zero]).comp 0 ht

lemma follow_coefficient (hu : DifferentiableAt ℝ u s)
    (he : AnalyticAt ℝ E (A.q (path u s))) (hw : AnalyticAt ℝ W (A.q (path u s)))
    (hv : ∀ᶠ y in 𝓝 (path u s), (A.point E e π ψ w y).Valid)
    (hl : DifferentiableAt ℝ π (path u s)) (hr : DifferentiableAt ℝ ψ (path u s)) :
    HasDerivAt (fun t => π (follow u s w t) (W (A.q (follow u s w t))))
      ((A.point E e π ψ w (path u s)).da (jet W (A.q (path u s)))
        (A.moved E V e π ψ u s w).J (deriv (fun t => delta A.q w (follow u s w t)) 0)) 0 := by
  have hd := (h.change hu he hv hl hr).first_rate
    (Q := fun t => jet W (A.q (follow u s w t)))
    (by rw [follow_zero]; exact h.follow_field hu hw)
  rw [follow_zero] at hd
  exact hd

end Solves
end Sheet
end Transport
end STLC3
