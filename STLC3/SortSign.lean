/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SortOrientation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
open Tame.Preparation
variable {x y z : Value tiny} {a b : ℝ}

lemma Under.mul_nonpos (h : Under x y) (ha : a ≤ 0) (hx : y ≲ₐ z) :
    Slack (scalar tiny a*y) (scalar tiny a*x) z := by
  have ht := (h.2.scale hx).multiply (neg_nonneg.mpr (scalar_le.mpr ha)) (scalar_size tiny (-a))
  rw [neg_mul,neg_mul] at ht
  exact ht.negate

lemma Slack.coeff_pos (h : Slack (scalar tiny a*y) (scalar tiny b*x) (x+y))
    (hy : 0 < y) (hb : 0 ≤ b) (hx : Under x y) : a ≤ b :=
  ((h.scale (hx.weak.add (same _))).trans
    (hx.2.multiply (scalar_le.mpr hb) (scalar_size _ _))).scalar_le_of hy

lemma Slack.coeff_neg (h : Slack (scalar tiny a*y) (scalar tiny b*x) (x+y))
    (hy : 0 < y) (hb : b ≤ 0) (hx : Under y x) (he : x ≲ₐ y) : a ≤ b :=
  ((h.scale (he.add (same _))).trans (hx.mul_nonpos hb he)).scalar_le_of hy

end Scale

end STLC3
