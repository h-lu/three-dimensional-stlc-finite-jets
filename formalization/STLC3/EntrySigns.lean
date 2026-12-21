/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LogBalance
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


omit [IsStrictOrderedRing R] in
lemma Slack.le_zero (h : x ≪ₐ z) : Slack x 0 z :=
  .of_error (by rw [sub_zero]; exact h)

omit [IsStrictOrderedRing R] in
lemma Slack.ge_zero (h : x ≪ₐ z) : Slack 0 x z :=
  .of_error (by rw [zero_sub,Faint.neg_left]; exact h)

lemma Slack.negate (h : Slack (-x) (-y) z) : Slack y x z := by
  simpa only [neg_neg] using h.reverse

lemma Slack.multiply (h : Slack x y z) (ha : 0 ≤ a) (hb : a ≲ₐ 1) : Slack (a*x) (a*y) z :=
  (h.mul ha).scale (hb.bounded _)

lemma Slack.cancel (h : Slack (a*x) (a*y) z) (ha : 0 < a) (hb : 1 ≲ₐ a) : Slack x y z := by
  have hm : a⁻¹ ≲ₐ 1 := by
    have hh := hb.mul_left a⁻¹
    rwa [mul_one,inv_mul_cancel₀ ha.ne'] at hh
  have hu := h.multiply (inv_pos.mpr ha).le hm
  rwa [inv_mul_cancel_left₀ ha.ne',inv_mul_cancel_left₀ ha.ne'] at hu

lemma Slack.reduce (h : Slack (x+u) y z) (hu : u ≪ₐ z) : Slack x y z :=
  h.adjust (by rw [add_sub_cancel_left]; exact hu) (by rw [sub_self]; exact no_cost _)

end Scale

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

open Monom
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}

variable {N a b : Value tiny} {E : Spot}


def entryTerm (S : Spot) (P : Pattern C) (j : Label m) (M : Value tiny) :=
  S.torque P j + (S.ax M-scalar tiny (V.height j))*(M*C.l₀ j S)

lemma entry_pos (hn : 0 < C.ε) (he : T ≍ₐ M)
    (hh : Slack (S.contest C i j T M) (C.sign*S.drive P j M) R) :
    Slack (S.entryTerm P j M) (S.radialCost C i T) R := by
  rw [exit_formula he,C.sign_pos hn,one_mul,one_mul,drive] at hh
  obtain ⟨e,he,hh⟩ := hh
  rw [entryTerm,torque]
  exact ⟨e,he,by linarith⟩

lemma entry_neg (hn : C.ε < 0) (he : T ≍ₐ M)
    (hh : Slack (S.contest C i j T M) (C.sign*S.drive P j M) R) :
    Slack (S.radialCost C i T) (S.entryTerm P j M) R := by
  rw [exit_formula he,C.sign_neg hn,neg_one_mul,neg_one_mul,drive] at hh
  obtain ⟨e,he,hh⟩ := hh
  rw [entryTerm,torque]
  exact ⟨e,he,by linarith⟩

end Spot
end FastSector

end STLC3
