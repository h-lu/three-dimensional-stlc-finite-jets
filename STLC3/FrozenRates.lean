/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UnitHeight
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


structure Frozen (S : Spot) (Y : Space → Space) (d R : Value tiny) : Prop where
  x : d*S.vx Y ≲ₐ S.x
  y : d*S.vy Y ≲ₐ S.y
  z : d*S.vz Y ≲ₐ R
  rx : d*S.x*S.pay (push Y eX) ≲ₐ R
  ry : d*S.y*S.pay (push Y eY) ≲ₐ R
  rz : d*S.pay (push Y eZ) ≲ₐ 1

lemma Basic.pay_bound (h : S.Basic) (C : Lens V) (i : Label m) (v : Space) :
    S.pay (push (C.vector i) v) ≲ₐ 1 := by
  rw [h.push_pay]
  exact (((h.majorant (grad_an (C.u_an _) _)).mul_bound h.bx).add
    ((h.majorant (grad_an (C.f_an _) _)).mul_bound h.by')).add
      ((h.majorant (grad_an (C.g_an _) _)).mul_bound h.unit.upper)

lemma Units.freeze (h : S.Units V i d) (hb : S.Basic) (hr : AxisChoice.Ready F X)
    (C : Lens V) (hm : S.mass ≲ₐ R) (hy : R ≲ₐ S.y)
    (hz : d*S.z ≲ₐ R) (hp : d*S.pay (C.vector i) ≲ₐ R) (hg : S.Regular (C.G i)) :
    S.Frozen (C.vector i) d R := by
  refine ⟨h.first hb C,(h.plane hb C hr (hz.trans hy)).1,h.height hb hr C hm hy hz hp,?_,?_,
    h.bounded.mul_bound (hb.pay_bound C i eZ)⟩
  · obtain ⟨hx,_⟩ := h.height_gradient hb hr C hm hy hz hp hg
    have hu := ((h.bounded.bounded S.x).mul_bound (hb.majorant (grad_an (C.u_an i) eX)))
    have hf := h.side hb C hr (hz.trans hy)
    rw [← mul_assoc] at hx hf
    rw [hb.push_pay,mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc]
    exact (((hu.mul_right _).trans (S.xp_size.trans hm)).add
      ((hf.mul_right _).trans (S.yp_size.trans hm))).add (hx.mul_bound hb.unit.upper)
  obtain ⟨_,hy'⟩ := h.height_gradient hb hr C hm hy hz hp hg
  have ht := h.bounded.bounded S.y
  have hu := ((ht.trans hb.narrow.weak).mul_bound (hb.majorant (grad_an (C.u_an i) eY)))
  have hf := ht.mul_bound (hb.majorant (grad_an (C.f_an i) eY))
  rw [← mul_assoc] at hy'
  rw [hb.push_pay,mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc]
  exact (((hu.mul_right _).trans (S.xp_size.trans hm)).add
    ((hf.mul_right _).trans (S.yp_size.trans hm))).add (hy'.mul_bound hb.unit.upper)

end Spot
end FastSector

end STLC3
