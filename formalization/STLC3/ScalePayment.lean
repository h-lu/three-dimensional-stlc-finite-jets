/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SelectedTest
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

variable {d : Label m × Bool} {P₀ : Pattern C} {a b c : Value tiny}


lemma p_small (S : Spot) (C : Lens V) : S.P C ≲ₐ S.mass := (S.p_size C).1.trans S.xp_size
lemma q_small (S : Spot) (C : Lens V) : S.Q C ≲ₐ S.mass := (S.q_size C).1.trans S.yp_size

lemma mass_bound (hp : S.P C ≲ₐ R) (hq : S.Q C ≲ₐ R) : S.mass ≲ₐ R := by
  rw [S.mass_eq C]
  exact hp.sum_bound hq

lemma mass_small (hp : S.P C ≪ₐ R) (hq : S.Q C ≪ₐ R) : S.mass ≪ₐ R := by
  rw [S.mass_eq C]
  exact hp.sum_small hq

lemma Basic.z_error (h : S.Basic) (ha : a*S.mass ≪ₐ R) (hb : a*S.budget ≪ₐ R) :
    a*S.z ≪ₐ R := by
  have he := h.altitude (left_abs _ _) (right_abs _ _)
  have hf := he.mul_left a
  rw [mul_add] at hf
  exact hf.faint (ha.mul_abs.add hb.mul_abs)

lemma Basic.pay_z (h : S.Basic) (C : Lens V) (hz : a*S.z ≪ₐ R)
    (ht : a*S.atPlane (C.G i) - b ≪ₐ R) (hb : b ≲ₐ R) :
    a*S.vz (C.vector i)*S.pz - b ≪ₐ R := by
  have he : S.vz (C.vector i) - S.atPlane (C.G i) ≲ₐ S.z := h.trace_error (C.g_an i)
  have hd := (he.mul_left a).faint hz
  rw [mul_sub] at hd
  have hu := (hd.step ht).mul_bound h.unit.upper
  have hp := hb.mul_small h.unit.error
  rw [sub_mul] at hu
  rw [mul_sub,mul_one] at hp
  exact hu.step hp

lemma Basic.off_y (h : S.Basic) (C : Lens V) (i : Label m)
    (hy : a*S.Yp ≪ₐ R) (hz : a*S.z ≪ₐ R) :
    a*S.vy (C.vector i)*S.py -
      a*(along tiny fun s => C.f i ((S.q s).1,0))*S.py ≪ₐ R := by
  have he := ((h.off (C.f_an i)).mul_left a).mul_right S.py
  rw [mul_add,add_mul] at he
  have h₁ := hy
  rw [Yp,← mul_assoc,mul_right_comm] at h₁
  rw [← sub_mul,← mul_sub]
  apply he.faint
  apply Faint.add
  · rw [mul_right_comm]
    exact h₁.mul_abs
  exact hz.mul_abs.mul_bound h.by'

end Spot
end FastSector

end STLC3
