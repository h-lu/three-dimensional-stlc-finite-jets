/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PlanSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m : ℕ} {X : System m} {D : PriceData X} {F : Frame} {b : ℝ≥0}
    {x : Plane} {s r : State × ℝ} {l δ : ℝ} {w u v : Plan m} {a c : State}
    {B : X.Region}


theorem Plan.Fits.transport (h : w.Fits B δ a) (h' : w.Fits B δ c) :
    ‖(w.finish X a - w.finish X c) - (a-c)‖ ≤ B.K*(2*‖a-c‖)*w.time := by
  obtain ⟨p,hp,he,hpb⟩ := h.chart.valid h.pos h.time h.size
  obtain ⟨q,hq,he',hqb⟩ := h'.chart.valid h'.pos h'.time h'.size
  have hh := hp.flow_increment hq B ((w.schedule.play ()).admissible _)
    (B.short_lip (h.time.trans_lt h.chart.hor)) hpb hqb
    (left_mem_Icc.mpr h.pos.time_nonneg) (right_mem_Icc.mpr h.pos.time_nonneg)
  simpa only [hp.initial,hq.initial,he,he',sub_zero,abs_of_nonneg (show 0 ≤ w.schedule.time () from h.pos.time_nonneg)] using! hh

namespace Frame

def restartRate (F : Frame) (b : ℝ≥0) (B : X.Region) :=
  (‖F.Z‖ + b*‖F.P‖)*B.K*2*F.invNorm

lemma restartRate_nonneg (F : Frame) (b : ℝ≥0) (B : X.Region) : 0 ≤ F.restartRate b B :=
  mul_nonneg (mul_nonneg (mul_nonneg (by positivity) B.Kpos.le) (by norm_num)) F.invNorm_nonneg

lemma coord_bound (F : Frame) (a c : State) :
    ‖a-c‖ ≤ F.invNorm * (‖F.P a-F.P c‖ + |F.Z a-F.Z c|) := by
  have hh := F.norm_point (F.P (a-c)) (F.Z (a-c))
  rw [point_coord,map_sub,map_sub] at hh
  exact hh

theorem restart_bound (F : Frame) (b : ℝ≥0) (x : Plane) (h : w.Fits B δ a)
    (h' : w.Fits B δ c) :
    F.Z (w.finish X a) - F.Z (w.finish X c) +
      b*(‖x-F.P (w.finish X a)‖-‖x-F.P (w.finish X c)‖) ≤
      F.Z a-F.Z c + b*‖F.P a-F.P c‖ +
      F.restartRate b B * w.time * (‖F.P a-F.P c‖ + |F.Z a-F.Z c|) := by
  let y := w.finish X a
  let z := w.finish X c
  let e := (y-z) - (a-c)
  have hb := F.coord_bound a c
  have he : ‖e‖ ≤ B.K*(2*(F.invNorm*(‖F.P a-F.P c‖ + |F.Z a-F.Z c|)))*w.time :=
    (h.transport h').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by norm_num)) B.Kpos.le)
        h.pos.time_nonneg)
  have hz := (le_abs_self (F.Z e)).trans (F.Z.le_opNorm e)
  have hp : ‖F.P y-F.P z‖ ≤ ‖F.P a-F.P c‖ + ‖F.P‖ * ‖e‖ := by
    have hh := F.P.le_opNorm e
    simp only [e,map_sub] at hh
    exact (norm_le_norm_sub_add _ (F.P a-F.P c)).trans
      ((add_le_add hh le_rfl).trans_eq (add_comm _ _))
  have ht := dist_triangle x (F.P z) (F.P y)
  rw [dist_comm (F.P z) (F.P y)] at ht
  simp only [dist_eq_norm] at ht
  have hd := mul_le_mul_of_nonneg_left (show ‖x-F.P y‖ - ‖x-F.P z‖ ≤
      ‖F.P a-F.P c‖ + ‖F.P‖ * ‖e‖ by linarith only [hp,ht]) b.coe_nonneg
  have hu := mul_le_mul_of_nonneg_left he (show 0 ≤ ‖F.Z‖ + b*‖F.P‖ by positivity)
  change F.Z (y-z-(a-c)) ≤ _ at hz
  rw [map_sub,map_sub,map_sub] at hz
  unfold restartRate
  dsimp [e,y,z] at hz hd hu
  linarith only [hz,hd,hu]
end Frame

namespace PriceData.Optimal

lemma slice_cost (h : D.Optimal F b l x s w) (g : w.Slice X s.1 u v) :
    u.time ≤ u.cost := by
  apply g.before.time_le_cost
  intro i hi
  exact D.prices i (h.layout ▸ g.subset hi)

theorem restart (h : D.Optimal F b l x s w) (g : w.Slice X s.1 u v) (hr : r ∈ D.S) :
    let q := u.finish X s.1
    l*u.cost ≤ F.Z r.1-F.Z q + b*‖F.P r.1-F.P q‖ +
      F.restartRate b D.B * v.time * (‖F.P r.1-F.P q‖ + |F.Z r.1-F.Z q|) := by
  have hv := g.rest_le.trans h.time
  have hh := D.value_le F b l x (o := v.record X r)
    ⟨r,hr,v,g.layout.trans h.layout,g.after,hv,rfl⟩
  rw [← h.eq] at hh
  simp only [Frame.objective,Plan.record,← g.cost,← g.finish] at hh
  have ht := F.restart_bound b x (D.fits hr g.after hv) (g.fits h.fits).rest
  dsimp only
  linarith only [ht,hh]
end PriceData.Optimal
end STLC3
