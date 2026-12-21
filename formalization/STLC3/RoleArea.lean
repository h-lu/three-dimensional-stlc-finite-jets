/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SwitchCancellation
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


lemma Basic.horizontal_area (hb : S.Basic) (hr : AxisChoice.Ready F X)
    (C : Lens V) (hi : F.P (X.vertex i 0) ≠ 0)
    (hh : S.Radial V i) (hz : S.z ≲ₐ S.y) : S.y ≲ₐ S.spin (C.vector i) := by
  have he := (hb.axis_bounds C hr i).1
  have ht : S.x*S.vy (C.vector i) ≪ₐ S.y := by
    apply (he.mul_left _).faint
    rw [mul_add]
    exact hh.2.mul_abs.add ((hb.small.bounded _).trans (abs_sum (same _) hz))
  have hd := (hb.xrate.1.mul_right _).faint ht
  have hu := (hb.radix C hi).lower
  have hm : S.y ≲ₐ S.dy*S.vx (C.vector i) := by
    simpa only [mul_one] using hb.yrate.2.mul ((scalar_lower (C.U_ne hi)).trans hu)
  have hs := (hd.trans hm).equivalent_sub.lower
  rw [spin,← Dominated.neg_right,neg_sub]
  exact hm.trans hs

lemma Basic.vertical_area (hb : S.Basic) (hr : AxisChoice.Ready F X)
    (C : Lens V) (hh : S.Lateral V i) (hz : S.z ≲ₐ S.y) :
    S.x*S.y ≲ₐ (S.y/S.x^(V.height i))*S.spin (C.vector i) := by
  have hv := hb.transverse C hr hh.1 hh.2.1 (hz.faint hh.2.1)
  have hx := hb.xrate.2.mul ((scalar_factor (C.side_lead hr hh.1).1 _).2.trans hv.lower)
  have he : S.dy*S.vx (C.vector i) ≪ₐ S.x*S.x^(V.height i) := by
    by_cases hi : X.vertex i 0 = 0
    · rw [mul_comm]
      exact (hb.vx_slow C hi).mul_faint (hb.yrate.1.faint hh.2.1)
    exact (hb.yrate.1.faint (hh.2.2 hi)).mul_bound (hb.vx_bound C _)
  have ht := (hx.trans (he.trans hx).equivalent_sub.lower).mul_left (S.y/S.x^(V.height i))
  rw [mul_left_comm,div_mul_cancel₀ _ (pow_ne_zero _ hb.xp.ne')] at ht
  exact ht

lemma Role.area {p : Label m × Bool} (hh : S.Role V p) (hb : S.Basic)
    (hr : AxisChoice.Ready F X) (C : Lens V)
    (hi : X.vertex p.1 0 ≠ 0 → F.P (X.vertex p.1 0) ≠ 0) (hz : S.z ≲ₐ S.y) :
    S.x*S.y ≲ₐ Lens.timeScale (V := V) p S * S.spin (C.vector p.1) := by
  rcases p with ⟨i,_|_⟩
  · exact hb.vertical_area hr C hh hz
  have hu : S.Radial V i := hh
  exact (hb.horizontal_area hr C (hi hu.1) hu hz).mul_left _

end Spot
end FastSector

end STLC3
