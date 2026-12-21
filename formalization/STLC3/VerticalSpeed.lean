/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.HorizontalSpeed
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


lemma vertical_fast (hi : X.vertex i 0 ≠ 0) (ho : V.order i = some k)
    (hh : S.y ≪ₐ S.x*S.x^k) :
    T ≲ₐ S.x^k ∧ S.y ≪ₐ S.x^k ∧ S.z ≪ₐ S.x^k := by
  have hb : S.span V i ≲ₐ S.x*S.x^k := by
    rw [span,size,ho,AxisChoice.size_some]
    exact hh.weak.add (same _)
  have hp := ((h.axis hi).1.trans hb).remove_left h.xp.ne'
  exact ⟨hp,hh.trans (h.toBasic.small.bounded _).weak,
    (h.axis hi).2.small (hb.faint (h.toBasic.small.bounded _)) (h.price.trans hp)⟩

lemma vy_main (ho : V.order i = some k) (hy : S.y ≪ₐ S.x^k) (hz : S.z ≪ₐ S.x^k) :
    S.vy (C.vector i) ∼ₐ scalar tiny (C.side i k) * S.x^k ∧
    S.vz (C.vector i) ≲ₐ S.x^k := by
  have hb := (h.toBasic.axis_bounds C h.ready i).2
  rw [size,ho,AxisChoice.size_some] at hb
  exact ⟨h.toBasic.transverse C h.ready ho hy hz,hb.trans
    ((Dominated.abs_left.mpr (same _)).add (abs_sum hy.weak hz.weak))⟩

lemma vertical_spin (ho : V.order i = some k) (hy : S.y ≪ₐ S.x^k) (hz : S.z ≪ₐ S.x^k)
    (hh : X.vertex i 0 ≠ 0 → S.y ≪ₐ S.x*S.x^k) :
    S.spin (C.vector i) ∼ₐ S.dx * (scalar tiny (C.side i k) * S.x^k) := by
  have he : S.dy * S.vx (C.vector i) ≪ₐ S.x*S.x^k := by
    by_cases hi : X.vertex i 0 = 0
    · rw [mul_comm]
      exact (h.toBasic.vx_slow C hi).mul_faint (h.toBasic.yrate.1.faint hy)
    exact (h.toBasic.yrate.1.faint (hh hi)).mul_bound (h.toBasic.vx_bound C i)
  have hd := he.trans (h.toBasic.xrate.2.mul (scalar_factor (C.side_lead h.ready ho).1 _).2)
  rw [Equivalent,spin,sub_right_comm,← mul_sub]
  exact ((h.vy_main ho hy hz).1.error.mul_left _).sub hd

lemma vertical_sign (ho : V.order i = some k) (hy : S.y ≪ₐ S.x^k) (hz : S.z ≪ₐ S.x^k)
    (hh : X.vertex i 0 ≠ 0 → S.y ≪ₐ S.x*S.x^k) :
    0 < -C.ε * C.side i k := by
  have ht := ((h.vertical_spin ho hy hz hh).mul_left (-scalar tiny C.ε)).symm.pos h.sense
  rw [mul_left_comm,← mul_assoc (-scalar tiny C.ε)] at ht
  exact scalar_pos.mp (pos_of_mul_pos_left (pos_of_mul_pos_right ht h.toBasic.dxp.le)
    (pow_nonneg h.xp.le _))

end Active
end Spot
end FastSector

end STLC3
