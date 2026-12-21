/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SideRecovery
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


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

variable {e : FastLabel F X}

open Monom
namespace Spot
variable {f : Space → ℝ} {u₀ : ℝ × ℝ → ℝ}

namespace Pivot
variable (h : S.Pivot P e)
include h

lemma order_v (hi : (i,false) ∈ P.roles) : (V.pivot e).order i = some (V.height i) := by
  have hs := h.valid.l_size hi S
  have he := (h.v_speed hi).size.trans (scalar_factor (neg_ne_zero.mpr C.ε_ne) _)
  have hn := pow_ne_zero (V.height i) h.xp.ne'
  have ht := ((comparable_self (C.l₀ i S)).mul (h.x_size.pow (V.height i))).trans
    (hs.mul (comparable_self _))
  rw [div_mul_cancel₀ _ hn] at ht
  have hy := (h.lateral hi).2.1.trans ((h.x_size.pow _).2)
  apply h.plane.recover (C.pivot e) h.valid.ready _ (h.y_size.1.faint hy) (h.z_bound.faint hy)
  have hv := he.trans ht.symm
  rw [mul_comm,mul_comm (C.l₀ i S)] at hv
  exact hv.cancel (h.weight h.valid hi).ne'

lemma height_v (hi : (i,false) ∈ P.roles) : (V.pivot e).height i = V.height i := by
  rw [View.height,h.order_v hi]
  rfl

lemma side_pos (hi : (i,false) ∈ P.roles) :
    0 < -(C.pivot e).ε * (C.pivot e).side i ((V.pivot e).height i) := by
  let D := S.slide C e
  let U := C.pivot e
  have hy := (h.lateral hi).2.1.trans ((h.x_size.pow _).2)
  have ht := h.plane.transverse U h.valid.ready (h.order_v hi)
    (h.y_size.1.faint hy) (h.z_bound.faint hy)
  have hu := (ht.mul_left (C.l₀ i S)).symm.trans (h.v_speed hi)
  have hn : (-C.sign) * (-C.sign) = 1 := by
    rw [neg_mul_neg]
    exact congrArg (scalar tiny) C.ε_sq
  have hh := hu.mul_left (-C.sign)
  rw [← mul_assoc (-C.sign) (-C.sign),hn,one_mul,mul_left_comm (-C.sign),← mul_assoc (-C.sign)] at hh
  have hp := pos_of_mul_pos_right (hh.pos h.yp) (h.weight h.valid hi).le
  rw [h.height_v hi]
  exact scalar_pos.mp (pos_of_mul_pos_left hp (pow_pos h.plane.xp _).le)

lemma horizontal_new (hi : (i,true) ∈ P.roles) : (S.slide C e).Radial (V.pivot e) i := by
  have ht := h.h_speed hi
  have hu := (h.x_size.1.mul_right _).faint (ht.trans h.y_size.2)
  refine ⟨(h.horizontal hi).1,?_⟩
  rw [mul_comm]
  suffices ht : (S.slide C e).size (V.pivot e) i ≪ₐ (S.slide C e).y / (S.slide C e).x by
    simpa only [div_mul_cancel₀ _ h.plane.xp.ne'] using ht.mul_right (S.slide C e).x
  apply h.plane.axis_small (C.pivot e) h.valid.ready
  · exact (h.plane.small.bounded _).swap.into_ratio h.plane.xp.ne'
  · exact (h.plane.small.bounded _).swap.trans
      (h.z_bound.trans h.y_size.2) |>.into_ratio h.plane.xp.ne'
  exact hu.swap.into_ratio h.plane.xp.ne'

lemma vertical_new (hi : (i,false) ∈ P.roles) : (S.slide C e).Lateral (V.pivot e) i := by
  rw [Lateral,h.height_v hi]
  have ht := h.lateral hi
  exact ⟨h.order_v hi,h.y_size.1.faint (ht.2.1.trans (h.x_size.2.pow _)),
    fun hn => h.y_size.1.faint ((ht.2.2 hn).trans (h.x_size.2.mul (h.x_size.2.pow _)))⟩

end Pivot
end Spot
end FastSector

end STLC3
