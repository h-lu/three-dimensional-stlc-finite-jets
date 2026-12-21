/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Restart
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


lemma save_bound {H Δ α b u : ℝ} (hH : 0 ≤ H) (ha : 0 ≤ α)
    (ha' : α < 1) (hb : α*(1+2*b) ≤ b) (hb' : 0 ≤ b) (hu : 0 ≤ u)
    (hh : u ≤ Δ+b*H+α*(H+|Δ|)) :
    u ≤ (1+α)*(Δ+2*b*H) := by
  have ht := mul_le_mul_of_nonneg_right hb hH
  rcases le_total 0 Δ with hd|hd
  · rw [abs_of_nonneg hd] at hh
    linarith only [hh,ht,mul_nonneg ha (mul_nonneg hb' hH)]
  rw [abs_of_nonpos hd] at hh
  have hr : u ≤ (1-α)*(Δ+2*b*H) := by linarith only [hh,ht]
  have hi : 0 ≤ Δ+2*b*H := nonneg_of_mul_nonneg_right (hu.trans hr) (by linarith)
  exact hr.trans (mul_le_mul_of_nonneg_right (by linarith) hi)

namespace PriceData.Optimal

def Light (D : PriceData X) (F : Frame) (b : ℝ≥0) (w : Plan m) :=
  F.restartRate b D.B*w.time < 1 ∧ F.restartRate b D.B*w.time*(1+2*b) ≤ b

lemma rate (_h : D.Optimal F b l x s w) (g : w.Slice X s.1 u v) :
    0 ≤ F.restartRate b D.B*v.time ∧
    F.restartRate b D.B*v.time ≤ F.restartRate b D.B*w.time :=
  ⟨mul_nonneg (F.restartRate_nonneg b D.B) g.after.time_nonneg,
    mul_le_mul_of_nonneg_left g.rest_le (F.restartRate_nonneg b D.B)⟩

theorem saved (h : D.Optimal F b l x s w) (g : w.Slice X s.1 u v) (hr : r ∈ D.S)
    (hl : 0 ≤ l) (hs : Light D F b w) :
    let q := u.finish X s.1
    l*u.cost ≤ (1+F.restartRate b D.B*v.time) * (F.Z r.1-F.Z q + 2*b*‖F.P r.1-F.P q‖) := by
  obtain ⟨h₁,h₂⟩ := h.rate g
  apply save_bound (norm_nonneg _) h₁ (h₂.trans_lt hs.1)
    ((mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ 1+2*(b:ℝ))).trans hs.2)
    b.coe_nonneg (mul_nonneg hl (g.before.time_nonneg.trans (h.slice_cost g)))
  exact h.restart g hr

theorem raised (h : D.Optimal F b l x s w) (g : w.Slice X s.1 u v) (hr : r ∈ D.S)
    (hl : 0 ≤ l) (hs : Light D F b w) {y : ℝ}
    (hy : y ≤ (1-F.restartRate b D.B*v.time)*(l*u.cost)) :
    let q := u.finish X s.1
    F.Z q+y ≤ F.Z r.1 + 2*b*‖F.P r.1-F.P q‖ := by
  let α := F.restartRate b D.B*v.time
  have ha : 0 ≤ α := (h.rate g).1
  have hu := mul_nonneg hl (g.before.time_nonneg.trans (h.slice_cost g))
  have hd : (1+α)*y ≤ l*u.cost := by
    refine (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 1+α)).trans ?_
    change (1+α)*((1-α)*(l*u.cost)) ≤ _
    linarith only [mul_nonneg (sq_nonneg α) hu]
  have hh := (le_of_mul_le_mul_left (hd.trans (h.saved g hr hl hs))
    (by positivity : 0 < 1+α))
  dsimp only
  linarith only [hh]

theorem no_contact (h : D.Optimal F b l x s w) (g : w.Slice X s.1 u v) (hr : r ∈ D.S)
    (hl : 0 < l) (hs : F.restartRate b D.B*w.time < 1) (ht : 0 < u.time)
    (he : F.P (u.finish X s.1) = F.P r.1) :
    F.Z (u.finish X s.1) < F.Z r.1 := by
  by_contra! hd
  have hh := h.restart g hr
  dsimp only at hh
  rw [he,sub_self,norm_zero,abs_of_nonpos (sub_nonpos.mpr hd)] at hh
  have hh' := mul_nonneg (sub_pos.mpr ((h.rate g).2.trans_lt hs)).le (sub_nonneg.mpr hd)
  linarith only [hh,hh',mul_pos hl (ht.trans_le (h.slice_cost g))]

theorem shortfall (h : D.Optimal F b l x s w) (g : w.Slice X s.1 u v) (hr : r ∈ D.S)
    (hl : 0 < l) (hs : F.restartRate b D.B*w.time < 1) (ht : 0 < u.time)
    (he : F.P (u.finish X s.1) = F.P r.1) :
    l*u.time < 2*(F.Z r.1 - F.Z (u.finish X s.1)) := by
  have hz := sub_pos.mpr (h.no_contact g hr hl hs ht he)
  have hh := h.restart g hr
  dsimp only at hh
  rw [he,sub_self,norm_zero,abs_of_pos hz] at hh
  have hh' := mul_lt_mul_of_pos_right ((h.rate g).2.trans_lt hs) hz
  linarith only [hh,hh',mul_le_mul_of_nonneg_left (h.slice_cost g) hl.le]

end PriceData.Optimal
end STLC3
