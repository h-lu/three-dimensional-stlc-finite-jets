/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PivotPlane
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

lemma y_size : (S.slide C e).y ≍ₐ S.y := h.y.size

lemma change_speed (i : Label m)
    (hx : T*S.floor.vx (C.vector i) ≲ₐ S.x)
    (hy : T*S.floor.vy (C.vector i) ≲ₐ S.y)
    (hz : T*S.floor.vz (C.vector i) ≲ₐ S.y) :
    T*(S.slide C e).vy ((C.pivot e).vector i) - T*S.floor.vy (C.vector i) ≪ₐ S.y := by
  have hd := h.y_dx
  rw [h.toBasic.ground_x (C.cy_an e)] at hd
  have ha := (hx.mul_right (S.floor.eval (grad (C.cy e) eX))).faint hd
  have hb := h.toBasic.planar.value (grad_an (C.cy_an e) eY)
  have hc := h.toBasic.planar.value (grad_an (C.cy_an e) eZ)
  rw [C.change_dy,show scalar tiny 1 = 1 from rfl] at hb
  rw [(C.change_vertical e).2.1,show scalar tiny 0 = 0 from rfl,sub_zero] at hc
  rw [slide,(h.toBasic.planar.image_velocity C e i).1,acted]
  convert (ha.add (hy.mul_small hb)).add (hz.mul_small hc) using 1
  ring

lemma change_climb (i : Label m) (ht : T ≪ₐ 1)
  (hx : T*S.floor.vx (C.vector i) ≲ₐ S.x)
  (hz : T*S.floor.vz (C.vector i) ≲ₐ R)
  (hg : P.G S ≲ₐ R) (hr : (S.slide C e).z ≲ₐ R) :
  T*(S.slide C e).atPlane ((C.pivot e).G i) - (T*S.floor.vz (C.vector i) +
    T*S.floor.vy (C.vector i)*S.floor.eval (grad (C.cz e) eY)) ≪ₐ R := by
  have hd := h.fixed_x (C.cz_an e) (h.toBasic.planar.location C e).2
    (h.z_control.2.2.trans hr) hg
  rw [h.toBasic.ground_x (C.cz_an e)] at hd
  have ha := (hx.mul_right (S.floor.eval (grad (C.cz e) eX))).faint hd
  have hc := h.toBasic.planar.value (grad_an (C.cz_an e) eZ)
  rw [(C.change_vertical e).2.2,show scalar tiny 1 = 1 from rfl] at hc
  have hb : T*(S.slide C e).vz ((C.pivot e).vector i) -
      T*(S.slide C e).atPlane ((C.pivot e).G i) ≪ₐ R := by
    rw [← mul_sub]
    exact (ht.bounded _).trans ((h.plane.trace_error ((C.pivot e).g_an i)).trans hr)
  apply hb.reverse.step
  rw [slide,(h.toBasic.planar.image_velocity C e i).2,acted]
  convert ha.add (hz.mul_small hc) using 1
  ring

lemma h_speed (hi : (i,true) ∈ P.roles) :
    S.x*(S.slide C e).vy ((C.pivot e).vector i) ≪ₐ S.y :=
  (h.change_speed i ((same _).mul_bound (h.toBasic.planar.vx_bound C _))
    (h.drift hi).weak ((h.rise hi).weak.trans (h.bound h.valid))).resume (h.drift hi)

lemma v_speed (hi : (i,false) ∈ P.roles) :
    C.l₀ i S*(S.slide C e).vy ((C.pivot e).vector i) ∼ₐ -C.sign*S.y := by
  have ht := h.toReport.planar.l_speed h.valid hi (by rw [floor_z,mul_zero]; exact no_cost _)
  have hn : -C.sign*S.y ≍ₐ S.y := scalar_factor (neg_ne_zero.mpr C.ε_ne) _
  exact (h.change_speed i (h.toReport.planar.l_drift h.valid hi).weak (ht.upper.trans hn.1)
    ((h.scaled hi).bound.trans (h.bound h.valid))).trans hn.2 |>.step ht.error

end Pivot
end Spot
end FastSector

end STLC3
