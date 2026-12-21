/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SheetCoordinates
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


variable {u : ℝ → ℝ}


def path (u : ℝ → ℝ) (s : ℝ) := (s,u s)
def follow (u : ℝ → ℝ) (s w t : ℝ) := path u (s+t*w)
def offset (A : Sheet) (u : ℝ → ℝ) (s w : ℝ) := A.τ s*(w*deriv u s)

@[simp] lemma follow_zero (u : ℝ → ℝ) (s w : ℝ) : follow u s w 0 = path u s := by
  simp [follow]

lemma follow_rate (hu : DifferentiableAt ℝ u s) (w : ℝ) :
    HasDerivAt (follow u s w) (w,w*deriv u s) 0 := by
  have ha : HasDerivAt (fun t => s+t*w) w 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const w).const_add s
  have he := (show HasDerivAt u (deriv u s) (s+0*w) by
    simpa using hu.hasDerivAt).comp (0:ℝ) ha
  rw [mul_comm (deriv u s)] at he
  exact ha.prodMk he

lemma follow_map {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g r : Domain → G} (hu : DifferentiableAt ℝ u s) (w : ℝ)
    (hg : AnalyticAt ℝ g (path u s))
    (he : fderiv ℝ g (path u s) (0,1) = A.τ s • r (path u s)) :
    HasDerivAt (fun t => g (follow u s w t))
      (delta g w (path u s) + A.offset u s w • r (path u s)) 0 := by
  have hd := hg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (follow_rate hu w) (by simp)
  rw [show ((w,w*deriv u s):Domain) = (w,0) + (w*deriv u s) • ((0,1):Domain) by
    ext <;> simp, map_add,map_smul,he,smul_smul,mul_comm _ (A.τ s)] at hd
  exact hd

def moved (A : Sheet) (E V : Field) (e : State) (π ψ : Domain → Axis) (u : ℝ → ℝ) (s w : ℝ) :=
  (A.point E e π ψ w (path u s)).move (jet V (A.q (path u s))) (A.offset u s w)

namespace Solves
variable (h : A.Solves V (path u s))
include h

lemma follow_q (hu : DifferentiableAt ℝ u s) :
    HasDerivAt (fun t => A.q (follow u s w t)) (A.moved E V e π ψ u s w).J 0 :=
  follow_map (A := A) (r := A.velocity V) hu w h.state h.ode.self_of_nhds

lemma follow_p (hu : DifferentiableAt ℝ u s) :
    HasDerivAt (fun t => A.p (follow u s w t)) (A.moved E V e π ψ u s w).dp 0 := by
  have hd := follow_map (A := A) (r := A.adjoint V) hu w h.dual h.adj.self_of_nhds
  rw [adjoint,smul_neg,← sub_eq_add_neg] at hd
  exact hd

lemma follows (hu : DifferentiableAt ℝ u s) (hw : AnalyticAt ℝ W (A.q (path u s))) :
    HasDerivAt (fun t => A.payment W (follow u s w t))
      ((A.moved E V e π ψ u s w).change (jet W (A.q (path u s)))) 0 := by
  have hd := hw.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (h.follow_q (E := E) (e := e) (π := π) (ψ := ψ) (w := w) hu) (by simp)
  have he := (h.follow_p (E := E) (e := e) (π := π) (ψ := ψ) (w := w) hu).clm_apply hd
  simp only [Function.comp_apply,follow_zero] at he
  exact he

end Solves
end Sheet
end Transport
end STLC3
