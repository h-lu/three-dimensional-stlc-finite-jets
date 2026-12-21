/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LargeRadius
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

open Monom
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}

variable {N a b : Value tiny} {E : Spot}

namespace Charged
variable (h : S.Charged P i true T)
include h

lemma radius_velocity : S.vx (C.vector i) ≍ₐ 1 := by
  have hn := (mul_ne_zero_iff.mp (h.valid.radial _ h.member).ne').2
  have he : S.vx (C.vector i) ∼ₐ scalar tiny (C.U i) :=
    (h.toBasic.value (C.u_an i)).trans (scalar_lower hn)
  exact he.size.trans ⟨scalar_size _ _,scalar_lower hn⟩

lemma transverse_term (hv : S.x*S.vy (C.vector i) ≪ₐ S.y) (hy : S.Yp ≲ₐ R)
    (ht : T*S.x ≪ₐ R) :
    S.x*S.vx (C.vector i)*S.px + S.x*S.vz (C.vector i)*S.pz ≪ₐ R := by
  have hu := h.pay
  rw [Spot.pay] at hu
  have he := (hv.mul_right S.py).trans hy
  have hs := (Faint.neg_left.mpr ht).sub he
  convert hs using 1
  linear_combination S.x*hu

lemma individual_trace (hv : S.x*S.vy (C.vector i) ≪ₐ S.y)
    (hx : S.Xp ≪ₐ R) (hy : S.Yp ≲ₐ R) (hz : S.z ≲ₐ R) (ht : T*S.x ≪ₐ R) :
    S.x*S.atPlane (C.G i) ≪ₐ R := by
  have hh := h.transverse_term hv hy ht
  have hr : S.x*S.vx (C.vector i)*S.px ≪ₐ R := by
    rw [mul_comm S.x,mul_assoc]
    exact Faint.unit_mul h.radius_velocity.1 hx
  have hb := hh.sub hr
  rw [add_sub_cancel_left] at hb
  have hp := h.toBasic.unit.lower.mul_left (S.x*S.vz (C.vector i))
  rw [mul_one] at hp
  have hu := ((h.toBasic.trace_error (C.g_an i)).mul_left S.x).faint
    ((h.toBasic.small.bounded _).trans hz)
  rw [mul_sub] at hu
  exact hu.reverse.resume (hp.faint hb)

lemma individual_radius (hv : S.x*S.vy (C.vector i) ≪ₐ S.y)
    (hy : S.Yp ≲ₐ R) (hg : S.x*S.vz (C.vector i) ≪ₐ R) (ht : T*S.x ≪ₐ R) :
    S.Xp ≪ₐ R := by
  have hh := (h.transverse_term hv hy ht).sub (hg.mul_bound h.toBasic.unit.upper)
  rw [add_sub_cancel_right,mul_comm S.x,mul_assoc] at hh
  have he := h.radius_velocity.2.mul_right S.Xp
  rw [one_mul] at he
  exact he.faint hh

end Charged
end Spot
end FastSector

end STLC3
