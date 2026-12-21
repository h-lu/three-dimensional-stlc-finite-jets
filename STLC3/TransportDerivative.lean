/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CovariantDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport

namespace Point
variable {A : Point} {V W K : Jet} {x : State} {r u w : ℝ}

namespace Valid
variable (h : A.Valid)
include h


/-- The transverse part of a[E,V]+c DV e. This also deals with the
vertical component when E is not constant. -/
lemma components (V : Jet) (L : Axis) :
    A.a V*L (bracket A.E V) + A.c V*L (V.D A.e) =
      A.dotA V V 0*L A.U + A.dotB V V 0*L A.J +
      ((A.a V*A.F V + A.c V*A.p (V.D A.e) - A.dotB V V 0*A.p A.J)/A.z)*L A.e := by
  have e := h.general L (A.a V • bracket A.E V + A.c V • V.D A.e)
  simp only [map_add,map_smul,smul_eq_mul] at e
  simpa only [h.actual,h.actualB,zero_mul,sub_zero,F,pair] using e

lemma rows (V : Jet) :
    A.dotB V V 0*A.dp A.U - A.dotA V V 0*A.p (A.E.D A.U) =
      -A.a V*A.p (A.E.D (bracket A.E V)) +
      A.dotB V V 0*(A.change A.E-A.θ*A.dp A.e) -
      A.c V*A.p (A.E.D (V.D A.e)) +
      ((A.a V*A.F V + A.c V*A.p (V.D A.e) - A.dotB V V 0*A.p A.J)/A.z)*A.p (A.E.D A.e) := by
  have e := h.components V (A.p.comp A.E.D)
  simp only [ContinuousLinearMap.comp_apply] at e
  have f : A.dp A.U = A.dp A.E.v - A.θ*A.dp A.e := by
    rw [U,map_sub,map_smul,smul_eq_mul]
  rw [f,change]
  linear_combination e

/-- Exact formula for the derivative of G. It keeps the factor a on
the second bracket and on the vertical error involving θ. -/
lemma derivative (V : Jet) (H L : Hess) :
    A.dotG V H L 0 - A.a V*A.F (commutator A.E V H L) =
      A.ell V (A.nabU V) -
      A.a V*A.θ*A.p ((commutator A.E V H L).D A.e) +
      A.c V*A.p (L A.e A.U) +
      A.dotB V V 0*(A.change A.E-A.θ*A.dp A.e) -
      A.c V*A.p (A.E.D (V.D A.e)) +
      ((A.a V*A.F V + A.c V*A.p (V.D A.e) - A.dotB V V 0*A.p A.J)/A.z)*A.p (A.E.D A.e) := by
  rw [nabG,h.nabEll_eq]
  have f : A.p ((commutator A.E V H L).D A.U) =
      A.p ((commutator A.E V H L).D A.E.v) - A.θ*A.p ((commutator A.E V H L).D A.e) := by
    rw [U,map_sub,map_smul,map_sub,map_smul,smul_eq_mul]
  have g : A.F (commutator A.E V H L) = A.p ((commutator A.E V H L).D A.E.v) -
      A.p (A.E.D (bracket A.E V)) := by rw [F,pair,bracket,map_sub]; rfl
  rw [f,g]
  linear_combination h.rows V

end Valid
end Point
end Transport
end STLC3
