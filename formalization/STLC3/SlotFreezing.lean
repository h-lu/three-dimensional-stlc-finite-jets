/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotKnown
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

namespace Regular
variable (h : B.Regular u)
include h

lemma freeze_ad (t : ℝ → ℝ) (k : ℕ) (hw : AnalyticAt ℝ W 0) :
    (B.moved u).change (B.probe W t k u) ≲ₐ (B.atArc u).val (B.probe W t k u) := by
  refine freeze_rate (g := fun s => (B.body s).payment (ad (B.ref s) (B.field W t s) k))
    (f := B.A.payment (ad B.E W k)) (d := fun s => B.c s*(B.r s^k*t s))
    (v := fun s => ((B.moved u).B s).change (B.probe W t k u s))
    h.known (h.payment (ad_analytic h.ref hw k)) h.weight ?_ ?_
  · filter_upwards [h.field_near h.ref,h.field_near hw,h.solves] with s he hv hs
    filter_upwards [hs.state.continuousAt.tendsto.eventually he.eventually_analyticAt,
      hs.state.continuousAt.tendsto.eventually hv.eventually_analyticAt] with z hz hy
    exact linear_ad hz hy _ _ _ _ _ _
  · filter_upwards [h.scaled,h.basis,h.field_scaled t hw,
      (regular.scalar h.known).filter_mono tiny_le] with s hs hb he hu
    exact hs.follows (E := B.ref s) (e := B.F.point 0 1)
      (π := (B.body s).firstRow B.F (B.ref s) (B.weight s))
      (ψ := (B.body s).secondRow B.F (B.ref s) (B.weight s))
      (w := B.weight s) hu.differentiableAt (ad_analytic hb.field he k)

lemma freeze (t : ℝ → ℝ) (hw : AnalyticAt ℝ W 0) :
    (B.moved u).change (B.sample W t u) ≲ₐ (B.atArc u).val (B.sample W t u) := by
  have he : B.probe W t 0 u = B.sample W t u := by funext s; rw [probe,ad_zero]; rfl
  simpa only [he] using h.freeze_ad t 0 hw

lemma reference : (B.moved u).dE ≲ₐ (B.moved u).P := h.freeze B.r h.ref

lemma price : (B.atArc u).change (B.active u) ≲ₐ (B.atArc u).val (B.active u) := by
  have he : (B.moved u).change (B.active u) = (B.atArc u).change (B.active u) :=
    along_eq.mpr (Eventually.of_forall fun s => Point.move_price ..)
  rw [← he]
  exact h.freeze B.d h.vel

lemma transverse (t : ℝ → ℝ) (hw : AnalyticAt ℝ W 0) :
    (B.atArc u).alongA (B.active u) (B.sample W t u) (B.lag u) (B.tangentRate u)
      ≲ₐ (B.atArc u).a (B.sample W t u) := by
  unfold Site.alongA
  refine freeze_rate (g := fun s =>
      (B.body s).coefficient B.F (B.ref s) (B.field W t s) (B.weight s))
    (f := B.A.coefficient B.F B.E W 1) (d := fun s => t s/B.r s)
    h.known (h.coefficient hw) h.weight ?_ ?_
  · filter_upwards [h.solves,h.units] with s hs hu
    exact hs.state.eventually_analyticAt.mono fun z hz =>
      linear_coefficient hz hu.2.2 _ _ _ _ _ _ hu.2.1
  · filter_upwards [h.scaled,h.basis,h.field_scaled t hw,
      (regular.scalar h.known).filter_mono tiny_le] with s hs hb he hu
    exact hb.selected hs hu.differentiableAt he

end Regular
end Slot
end Transport
end STLC3
