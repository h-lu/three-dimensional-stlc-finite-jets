/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SpotUnits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

variable {d e : Value tiny} 

namespace Units
variable (h : S.Units V i d) (hb : S.Basic)
include h hb

variable (hr : AxisChoice.Ready F X)
include hr

lemma height (C : Lens V) (hm : S.mass ≲ₐ R) (hy : R ≲ₐ S.y)
    (hz : d*S.z ≲ₐ R) (hp : d*S.pay (C.vector i) ≲ₐ R) :
    d*S.vz (C.vector i) ≲ₐ R := by
  have h₁ := ((h.first hb C).mul_right _).trans (S.xp_size.trans hm)
  have h₂ := (((h.plane hb C hr (hz.trans hy)).1).mul_right _).trans (S.yp_size.trans hm)
  rw [pay,mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc] at hp
  have hh := hp.sub (h₁.add h₂)
  rw [add_sub_cancel_left] at hh
  have he := hb.unit.lower.mul_left (d*S.vz (C.vector i))
  rw [mul_one] at he
  exact he.trans hh

lemma profile (C : Lens V) (hm : S.mass ≲ₐ R) (hy : R ≲ₐ S.y)
    (hz : d*S.z ≲ₐ R) (hp : d*S.pay (C.vector i) ≲ₐ R) :
    d*S.atPlane (C.G i) ≲ₐ R := by
  have he := ((hb.trace_error (C.g_an i)).mul_left d).trans hz
  rw [mul_sub] at he
  have hh := (h.height hb hr C hm hy hz hp).sub he
  change d*S.vz (C.vector i) - (d*S.vz (C.vector i) - d*S.atPlane (C.G i)) ≲ₐ R at hh
  rwa [sub_sub_cancel] at hh

lemma height_gradient (C : Lens V) (hm : S.mass ≲ₐ R) (hy : R ≲ₐ S.y)
    (hz : d*S.z ≲ₐ R) (hp : d*S.pay (C.vector i) ≲ₐ R) (hg : S.Regular (C.G i)) :
    d*(S.x*S.eval (grad (C.g i) eX)) ≲ₐ R ∧ d*(S.y*S.eval (grad (C.g i) eY)) ≲ₐ R := by
  have he := h.profile hb hr C hm hy hz hp
  have hx := (((hg.control hb).2.1.mul_left d).trans he)
  have hh := (((hg.control hb).2.2.mul_left d).trans he)
  constructor
  · apply add_diff _ hx
    rw [← mul_sub]
    apply ((hb.error_x (C.g_an i)).mul_left d).trans
    rw [mul_left_comm]
    exact (hb.small.weak.bounded _).trans hz
  apply add_diff _ hh
  rw [← mul_sub]
  apply ((hb.error_y (C.g_an i)).mul_left d).trans
  rw [mul_left_comm]
  exact (hb.thin.weak.bounded _).trans hz

end Units
end Spot
end FastSector

end STLC3
