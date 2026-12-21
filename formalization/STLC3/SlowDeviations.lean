/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowAxisChoice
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

def err (G : FlowWord κ n) (o : State) (i : Fin n) (u : ℝ → ℝ) (W : Field) :=
  Skew.errorSize (area G.F o) (G.J i u) (G.value i u W)

namespace Slow
variable (h : G.Slow a)
include h

lemma deviations (L : Axis) (hw : AnalyticAt ℝ W 0) :
    Matched (fun i => (G.A i).deviation L W) := by
  constructor
  · intro i v hv
    exact Sheet.deviation_analytic L (h.state _ _ hv) (by rwa [h.zero i v hv])
  intro i j he
  have hk := right_open ((h.linked i j he).mono fun _ hs => hs.1)
  filter_upwards [hk.filter_mono tiny_le,h.moving i (fixed_inside (right_mem_Icc.mpr zero_le_one)),
    h.moving j (fixed_inside (left_mem_Icc.mpr zero_le_one))] with s hs hi hj
  have he' : (fun t => (G.A i).q (t,1)) =ᶠ[𝓝 s] fun t => (G.A j).q (t,0) := hs
  simp only [Sheet.deviation,Sheet.tangentAt,delta_eq hi.state,delta_eq hj.state,
    he'.deriv_eq,he'.eq_of_nhds]

lemma payments (hw : AnalyticAt ℝ W 0) : Matched (fun i => (G.A i).payment W) := by
  constructor
  · intro i v hv
    exact analytic_eval (h.dual _ _ hv)
      ((show AnalyticAt ℝ W ((G.A i).q (0,v)) by rwa [h.zero i v hv]).comp (h.state _ _ hv))
  intro i j he
  filter_upwards [(h.linked i j he).filter_mono tiny_le] with s hs
  rw [Sheet.payment,Sheet.payment,hs.1,hs.2]

end Slow

variable {o : State}

namespace Long
variable (H : G.Long a o)
include H

lemma area_le (i : Fin n) (u : ℝ → ℝ) (W : Field) : G.det i u W ≲ₐ G.err o i u W := by
  have he := fixed_map G.F.P (same (G.err o i u W))
    (f := fun s => skew (area G.F o) (G.J i u s) (G.value i u W s))
  simp_rw [Skew.project] at he
  rw [mag_smul,along_neg,abs_neg] at he
  have hg : 1 ≲ₐ mag tiny (fun _ => G.F.P o) := mag_unit tendsto_const_nhds H.nonzero
  have hh := (hg.mul_left |G.det i u W|).trans he
  rwa [mul_one,Dominated.abs_left] at hh

lemma area_change (i j : Fin n) (u v : ℝ → ℝ) (W : Field)
    (he : mag tiny (fun s => (G.A i).deviation (area G.F o) W (s,u s) -
      (G.A j).deviation (area G.F o) W (s,v s)) ≪ₐ M) :
    G.det i u W - G.det j v W ≪ₐ M := by
  have hd := small_map (mag_const G.F.P) he
  simp only [map_sub,Sheet.deviation,Skew.project,← sub_smul,mag_smul,along_sub,
    neg_sub_neg] at hd
  have hg : 1 ≲ₐ mag tiny (fun _ => G.F.P o) := mag_unit tendsto_const_nhds H.nonzero
  have hh := (hg.mul_left |G.det j v W-G.det i u W|).faint hd
  rw [mul_one,Faint.abs_left] at hh
  exact hh.reverse

lemma error_ne (i : Fin n) (hu : Inside u) : G.err o i u (G.Y (G.l i)) ≠ 0 := by
  intro he
  have hh := H.area_le i u (G.Y (G.l i))
  rw [he] at hh
  exact H.slow.active_ne i hu hh.zero

end Long
end FlowWord
end Transport
end STLC3
