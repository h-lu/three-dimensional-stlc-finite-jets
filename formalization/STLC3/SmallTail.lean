/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ArcSpeed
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


def SmallTail (z y c : R) := ∃ e : R, e ≪ₐ c ∧ z ≲ₐ |y| + |e|

namespace SmallTail
variable (h : SmallTail z y c)
include h

lemma bound (hy : y ≲ₐ x) (hc : c ≲ₐ x) : z ≲ₐ x := by
  obtain ⟨_,he,hz⟩ := h
  exact hz.trans (abs_sum hy (he.weak.trans hc))

lemma small (hy : y ≪ₐ x) (hc : c ≲ₐ x) : z ≪ₐ x := by
  obtain ⟨_,he,hz⟩ := h
  exact hz.faint (hy.sum_small (he.trans hc))

lemma shift (hy : y ≲ₐ x) : SmallTail z x c := by
  obtain ⟨e,he,hz⟩ := h
  exact ⟨e,he,hz.trans (abs_sum (hy.trans (left_abs _ _)) (right_abs _ _))⟩

lemma step (hh : u - z ≲ₐ x) (hy : y ≲ₐ x) : SmallTail u x c := by
  obtain ⟨e,he,hz⟩ := h.shift hy
  exact ⟨e,he,add_diff (hh.trans (left_abs _ _)) hz⟩

lemma absorb (hc : c ≲ₐ x) (hx : x ≲ₐ |y| + |z|) : x ≲ₐ y := by
  obtain ⟨e,he,hz⟩ := h
  exact Dominated.abs_right.mp ((hx.trans (abs_sum (left_abs _ _) hz)).absorb
    (Faint.abs_left.mpr (he.trans hc)))

omit h in
lemma of_bound (hz : z ≲ₐ y) (c : R) : SmallTail z y c :=
  ⟨0,no_cost _,hz.trans (left_abs _ _)⟩

end SmallTail

lemma Faint.ignore (h : x ≪ₐ y) (he : y ≪ₐ z) : x ≪ₐ z := h.trans he.weak

lemma Dominated.remove_left (h : x*y ≲ₐ x*z) (hx : x ≠ 0) : y ≲ₐ z := by
  rw [mul_comm x y,mul_comm x z] at h
  exact h.cancel hx

lemma Faint.remove_left (h : x*y ≪ₐ x*z) (hx : x ≠ 0) : y ≪ₐ z := by
  rw [mul_comm x y,mul_comm x z] at h
  exact h.cancel hx

end Scale

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

def Low (S : Spot) (M : Value tiny) := SmallTail S.z S.y M
def span (S : Spot) (V : View H) (i : Label m) := S.y + S.x*S.size V i

structure Active (S : Spot) (C : Lens V) (i : Label m) (M T : Value tiny) : Prop extends S.Basic where
  ready : AxisChoice.Ready F X
  plane : X.vertex i 0 ≠ 0 → F.P (X.vertex i 0) ≠ 0
  price : M ≲ₐ T
  charge : S.pay (C.vector i) = -T
  crossing : S.x * T ≲ₐ S.spin (C.vector i)
  sense : 0 < -scalar tiny C.ε * S.spin (C.vector i)
  axis : X.vertex i 0 ≠ 0 → S.x*T ≲ₐ S.span V i ∧ SmallTail S.z (S.span V i) M

end Spot
end FastSector

end STLC3
