/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowMaximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame.Preparation Tame.OnStrip SecondOrder

open Tame Tame.Radius

namespace FlowWord
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {i j a : Fin n}
    {L : Axis} {r M N : Value tiny} {u v : ℝ → ℝ} {w : ℝ} {b e : κ}
    {W V : Field}

variable {o : State}

namespace Maximum
variable (H : G.Maximum a o M)
include H

lemma rate (b : κ) (i : Fin n) (hw : w ∈ Icc (0:ℝ) 1) :
    mag tiny (fun s => fractionDr ((G.A i).deviation (area G.F o) (G.Y b)) (s,w)) ≪ₐ
      G.radius a*M :=
  Sheet.deviation_small (H.curve i hw) (H.align i hw (G.l i)) (H.align i hw b)
    (H.slow.moving i (fixed_inside hw)) (H.slow.length i) (H.slow.log i w)

lemma pay_rate (b : κ) (i : Fin n) (hw : w ∈ Icc (0:ℝ) 1) :
    mag tiny (fun s => fractionDr ((G.A i).payment (G.Y b)) (s,w)) ≪ₐ M :=
  Sheet.payment_small (H.curve i hw) (H.align i hw (G.l i)) (H.align i hw b)
    (H.slow.moving i (fixed_inside hw)) (H.slow.length i) (H.slow.dual_bound _ (fixed_inside hw))
    ((H.slow.charge_bound _ (fixed_inside hw)).2.trans H.fee) (same _)

theorem area_motion (b : κ) (i j : Fin n) (hu : Inside u) (hv : Inside v) :
    G.det i u (G.Y b) - G.det j v (G.Y b) ≪ₐ G.radius a*M :=
  H.toLong.area_change _ _ _ _ _ ((H.slow.deviations (area G.F o) (H.slow.field b)).travel
    H.max_solid (fun i _ => H.rate b i) i j hu hv)

theorem payment_motion (b : κ) (i j : Fin n) (hu : Inside u) (hv : Inside v) :
    G.pay i u (G.Y b) - G.pay j v (G.Y b) ≪ₐ M := by
  have he := (H.slow.payments (H.slow.field b)).travel H.solid (fun i _ => H.pay_rate b i) i j hu hv
  rwa [mag_real,Faint.abs_left,along_sub] at he

lemma payments (i : Fin n) (hu : Inside u) (b : κ) : G.pay i u (G.Y b) ≲ₐ M := by
  obtain ⟨j,rfl⟩ := H.slow.occurs b
  have hh := H.payment_motion (G.l j) i j hu (v := 1) (fixed_inside (right_mem_Icc.mpr zero_le_one))
  simpa only [sub_add_cancel] using hh.weak.add ((H.slow.cost j).trans H.fee)

lemma payments_small (hf : G.charge ≪ₐ M) (i : Fin n) (hu : Inside u) (b : κ) :
    G.pay i u (G.Y b) ≪ₐ M := by
  obtain ⟨j,rfl⟩ := H.slow.occurs b
  have hh := H.payment_motion (G.l j) i j hu (v := 1) (fixed_inside (right_mem_Icc.mpr zero_le_one))
  simpa only [sub_add_cancel] using hh.add ((H.slow.cost j).faint hf)

lemma error_ad (i : Fin n) (hu : Inside u) (e b : κ) (k : ℕ) :
    G.err o i u (ad (G.Y e) (G.Y b) k) ≲ₐ G.radius a*M := by
  have hg := H.slow.deviations (area G.F o) (ad_analytic (H.slow.field e) (H.slow.field b) k)
  exact strip_bound (hg.analytic i) H.max_solid (fun w hw =>
    ((H.curve i hw).iterates (H.align _ hw e) (H.align _ hw b) k).error) hu

end Maximum
end FlowWord
end Transport
end STLC3
