/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SmallTail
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

namespace Active
variable (h : S.Active C i M T)
include h


lemma low_fast (hi : X.vertex i 0 ≠ 0) (hh : S.x*S.size V i ≪ₐ S.y) :
    S.x*T ≲ₐ S.y ∧ S.Low M := by
  have hb : S.span V i ≲ₐ S.y := (same _).add hh.weak
  exact ⟨(h.axis hi).1.trans hb,(h.axis hi).2.shift hb⟩

lemma level_rate (hi : X.vertex i 0 ≠ 0) (hh : S.x*S.size V i ≪ₐ S.y) :
    S.x * S.vy (C.vector i) ≪ₐ S.y ∧ S.x * S.vz (C.vector i) ≪ₐ S.y := by
  obtain ⟨hp,hz⟩ := h.low_fast hi hh
  obtain ⟨e,he,hb⟩ := hz
  have hx := h.toBasic.small
  have hv := he.mul_left S.x
  have hy := hx.bounded S.y
  have ht : S.x * S.z ≪ₐ S.y := by
    apply (hb.mul_left _).faint
    rw [mul_add]
    exact hy.mul_abs.add ((hv.trans ((h.price.mul_left _).trans hp)).mul_abs)
  have hl : S.x * (|S.size V i|+(|S.y|+|S.z|)) ≪ₐ S.y := by
    rw [mul_add,mul_add]
    exact hh.mul_abs.add (hy.mul_abs.add ht.mul_abs)
  obtain ⟨hf,hg⟩ := h.toBasic.axis_bounds C h.ready i
  exact ⟨(hf.mul_left _).faint hl,(hg.mul_left _).faint hl⟩

lemma horizontal_spin (hi : X.vertex i 0 ≠ 0) (hh : S.x*S.size V i ≪ₐ S.y) :
    S.spin (C.vector i) ∼ₐ -(S.dy * scalar tiny (C.U i)) := by
  have hu := h.toBasic.radix C (h.plane hi)
  have hd := h.toBasic.yrate
  have he : S.dx * S.vy (C.vector i) ≪ₐ S.dy * scalar tiny (C.U i) := ((h.toBasic.xrate.1.mul_right _).faint (h.level_rate hi hh).1).trans
    (hd.2.trans (by rw [mul_comm]; exact (scalar_factor (C.U_ne (h.plane hi)) _).2))
  rw [Equivalent,spin,Faint.neg_right]
  convert he.sub (hu.error.mul_left S.dy) using 1
  ring

lemma horizontal_sign (hi : X.vertex i 0 ≠ 0) (hh : S.x*S.size V i ≪ₐ S.y) :
    0 < C.ε * C.U i := by
  have ht := ((h.horizontal_spin hi hh).mul_left (-scalar tiny C.ε)).symm.pos h.sense
  rw [neg_mul_neg,mul_left_comm] at ht
  exact scalar_pos.mp (pos_of_mul_pos_right ht h.toBasic.dyp.le)

end Active
end Spot
end FastSector

end STLC3
