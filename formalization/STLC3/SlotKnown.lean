/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TransportSlot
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

lemma parameters : one.Tuple (path u) := regular.point.prod (one.tuple_scalar h.known)

lemma limit : ∃ b ∈ Icc (0:ℝ) 1, Tendsto (path u) (𝓝[>] 0) (𝓝 (0,b)) := by
  obtain ⟨b,hb,ht⟩ := one_limit (one.tuple_scalar h.known) isCompact_Icc h.range
  exact ⟨b,hb,(show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
    nhdsWithin_le_nhds).prodMk_nhds ht⟩

lemma state_zero : Tendsto (fun s => B.A.q (path u s)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨b,hb,ht⟩ := h.limit
  simpa only [Function.comp_def,h.zero b hb] using ((h.state b hb).continuousAt.tendsto.comp ht)

lemma field_near (hw : AnalyticAt ℝ W 0) :
    ∀ᶠ s in tiny, AnalyticAt ℝ W (B.A.q (path u s)) :=
  (h.state_zero.eventually hw.eventually_analyticAt).filter_mono tiny_le

lemma field_scaled (t : ℝ → ℝ) (hw : AnalyticAt ℝ W 0) :
    ∀ᶠ s in tiny, AnalyticAt ℝ (B.field W t s) ((B.body s).q (path u s)) :=
  (h.field_near hw).mono fun _ he => units_analytic _ _ he

lemma payment (hw : AnalyticAt ℝ W 0) :
    one.known (fun s => B.A.payment W (path u s)) := by
  obtain ⟨b,hb,ht⟩ := h.limit
  exact h.parameters.call ht (analytic_eval (h.dual b hb)
    (hw.comp_of_eq (h.state b hb) (h.zero b hb)))

lemma area_known (hw : AnalyticAt ℝ W 0) :
    one.known (fun s => area B.F (delta B.A.q 1 (path u s)) (W (B.A.q (path u s)))) := by
  obtain ⟨b,hb,ht⟩ := h.limit
  have hj : AnalyticAt ℝ (delta B.A.q 1) (0,b) :=
    analytic_eval (h.state b hb).fderiv analyticAt_const
  have hk := hw.comp_of_eq (h.state b hb) (h.zero b hb)
  exact h.parameters.call ht (Turn.det_family ((B.F.P.analyticAt _).comp hj)
    ((B.F.P.analyticAt _).comp hk))

lemma coefficient (hw : AnalyticAt ℝ W 0) :
    one.known (fun s => B.A.coefficient B.F B.E W 1 (path u s)) := by
  simp only [Sheet.coefficient,firstRow,row_eq]
  exact one.div (h.area_known hw) (h.area_known h.ref)

end Regular
end Slot
end Transport
end STLC3
