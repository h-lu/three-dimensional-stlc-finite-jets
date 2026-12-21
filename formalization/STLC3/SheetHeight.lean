/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SheetEuler
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport.Sheet
open FastSector MonotoneChart Scale Tame.Preparation
variable {A B : Sheet} {F : Frame} {z : Domain} {r : ℝ} {w : PlaneWeight} {t L : ℕ}
open Taylor Tame.Radius

structure Bounds (A : Sheet) (F : Frame) (w : PlaneWeight) (L : ℕ) (r : ℝ) : Prop where
  state : AnalyticAt ℝ A.q (0,r)
  dual : AnalyticAt ℝ A.p (0,r)
  origin : A.q (0,r) = 0
  vertical : A.H F (0,r) = 1
  x : arc (A.X F) r ≲ₐ w.R
  y : arc (A.Y F) r ≲ₐ w.S
  p : w.R * arc (A.P F) r ≲ₐ grain^L
  q : w.S * arc (A.Q F) r ≲ₐ grain^L

namespace Bounds
variable (h : A.Bounds F w L r)
include h

lemma vertical_unit : 1 ≲ₐ arc (A.H F) r := by
  have ha : AnalyticAt ℝ (fun s => A.H F (s,r)) 0 := slice_an (eval_an h.dual _)
  rw [← Dominated.abs_right,arc,← mag_real]
  exact mag_unit (ha.continuousAt.tendsto.comp tiny_limit) (h.vertical.trans_ne one_ne_zero)

lemma reduced_height : arc (A.Z F) r ≲ₐ
    radialArc (A.Z F) r * arc (A.H F) r := by
  have hz : A.Z F (0,r) = 0 := by simp [Z,loc,h.origin]
  exact (lower (z_an h.state F) hz).trans (by
    simpa only [mul_one] using h.vertical_unit.mul_left (radialArc (A.Z F) r))

lemma plane : radialArc (A.X F) r * arc (A.P F) r +
    radialArc (A.Y F) r * arc (A.Q F) r ≲ₐ grain^L :=
  ((((upper (x_an h.state F)).trans h.x).mul_right _).trans h.p).add
    ((((upper (y_an h.state F)).trans h.y).mul_right _).trans h.q)

lemma height (hc : grain^t * along tiny (fun s => A.pairing s (s,r)) ≪ₐ grain^L) :
    grain^t * arc (A.Z F) r ≲ₐ grain^L ∧
      (0 < t → grain^t * arc (A.Z F) r ≪ₐ grain^L) := by
  rw [pairing_arc h.state F,mul_add] at hc
  have hu := h.reduced_height.mul_left (grain^t)
  have hl : grain^t ≲ₐ 1 := by simpa only [pow_zero] using grain_below (Nat.zero_le t)
  constructor
  · exact hu.trans (by
      simpa only [add_sub_cancel_left] using hc.weak.sub (hl.unit_mul h.plane))
  intro ht
  have hm : grain^t ≪ₐ 1 := by simpa only [pow_zero] using grain_later ht
  exact hu.faint (by
    simpa only [add_sub_cancel_left] using hc.sub ((hm.bounded _).trans h.plane))

end Bounds
end Transport.Sheet

end STLC3
