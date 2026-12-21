/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ExitEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
variable {R : Type} [_root_.Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y z u v w a b c : R}

lemma Slack.reverse (h : Slack x y z) : Slack (-y) (-x) z := by
  obtain ⟨e,he,hh⟩ := h
  exact ⟨e,he,by linarith⟩

lemma Slack.drop (h : Slack (x+y) z w) (hy : 0 ≤ y) : Slack x z w :=
  (Slack.of_le (le_add_of_nonneg_right hy) _).trans h

lemma Slack.move (h : Slack (x-y) (z-u) w) : Slack (x+u) (z+y) w := by
  obtain ⟨e,he,hh⟩ := h
  exact ⟨e,he,by linarith⟩

lemma Slack.undo (h : Slack (x+u) (z+y) w) : Slack (x-y) (z-u) w := by
  obtain ⟨e,he,hh⟩ := h
  exact ⟨e,he,by linarith⟩

lemma Slack.flip (ha : a < 0) (hb : a*a = 1) (hc : a ≲ₐ 1)
    (h : Slack (a*x) (a*y) z) : Slack y x z := by
  have hu := (h.mul (neg_pos.mpr ha).le).scale
    (Dominated.neg_left.mpr hc |>.bounded _)
  rw [← mul_assoc,← mul_assoc,neg_mul,hb,neg_one_mul,neg_one_mul] at hu
  simpa only [neg_neg] using hu.reverse

end Scale

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}


lemma _root_.STLC3.FastSector.Lens.sign_pos (he : 0 < C.ε) : C.sign = 1 :=
  (abs_of_pos (scalar_pos.mpr he)).symm.trans C.sign_abs

lemma _root_.STLC3.FastSector.Lens.sign_neg (he : C.ε < 0) : C.sign = -1 := by
  have hh : C.sign < 0 := along_lt.mpr (eventually_const.mpr he)
  have hx := C.sign_abs
  rw [abs_of_neg hh] at hx
  exact neg_eq_iff_eq_neg.mp hx

variable {P : Pattern C}

def torque (S : Spot) (P : Pattern C) (j : Label m) := scalar tiny ((P.a:ℝ)*P.B j)*P.G S

def slopeCost (S : Spot) (C : Lens V) (j : Label m) (M : Value tiny) :=
  (scalar tiny (V.height j) + S.ax M)*(M*C.l₀ j S)

def radialCost (S : Spot) (C : Lens V) (i : Label m) (T : Value tiny) := S.ay T*(T*C.d₀ i S)

lemma exit_formula (he : T ≍ₐ M) :
    S.contest C i j T M = C.sign*(S.ax M*(M*C.l₀ j S)-S.radialCost C i T) := by
  simp only [contest,radialCost,ax,priceOrder_eq he]

lemma exit_pos (hn : 0 < C.ε) (he : T ≍ₐ M)
    (hh : Slack (S.contest C i j T M) (-(C.sign*S.drive P j M)) R) :
    Slack (S.slopeCost C j M) (S.torque P j+S.radialCost C i T) R := by
  rw [exit_formula he,C.sign_pos hn,one_mul,one_mul,drive,neg_add_rev,neg_neg,← sub_eq_neg_add] at hh
  rw [slopeCost,add_mul,add_comm (scalar tiny (V.height j)*_),torque]
  exact hh.move

lemma exit_neg (hn : C.ε < 0) (he : T ≍ₐ M)
    (hh : Slack (S.contest C i j T M) (-(C.sign*S.drive P j M)) R) :
    Slack (S.torque P j+S.radialCost C i T) (S.slopeCost C j M) R := by
  rw [exit_formula he,C.sign_neg hn,neg_one_mul,neg_one_mul,neg_neg] at hh
  have hh' := hh.reverse
  rw [neg_neg,drive,neg_add_rev,neg_neg,← sub_eq_neg_add] at hh'
  rw [slopeCost,add_mul,add_comm (scalar tiny (V.height j)*_),torque]
  exact hh'.move

end Spot
end FastSector

end STLC3
