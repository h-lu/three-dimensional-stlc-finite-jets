/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TurnLinear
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


namespace Report
variable (h : S.Report P) (hv : P.Valid)
include h hv

lemma h_jacobian (hi : (i,true) ∈ P.roles) (ha : P.A i = 0)
    (hm : S.mass ≲ₐ R) (hg : P.G S ≲ₐ R) (hz : C.d₀ i S*S.z ≪ₐ R) :
    C.d₀ i S*S.y*S.pay (push (C.vector i) eY) ≪ₐ R := by
  have he := (P.horizontal h.toBasic h.lead hi (h.entry _)).2.2
  have hh := h.grad_y he hz hg
  rw [ha,mul_zero,show scalar tiny 0 = 0 from rfl,zero_mul,sub_zero] at hh
  have hu := h.toBasic.majorant (grad_an (C.u_an i) eY)
  have hf := h.toBasic.majorant (grad_an (C.f_an i) eY)
  have hx := ((h.unit hv hi).bounded _).trans (h.narrow.weak.mul_bound hu)
  have hy := ((h.unit hv hi).bounded _).trans ((same S.y).mul_bound hf)
  rw [h.toBasic.push_pay,mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc]
  simp only [mul_assoc _ S.y (S.eval _)]
  exact (((hx.mul_right _).trans (S.xp_size.trans hm)).add
    ((hy.mul_right _).trans (S.yp_size.trans hm))).add hh

lemma l_axis (hi : (i,false) ∈ P.roles) (hm : S.mass ≲ₐ R) (hy : R ≲ₐ S.y)
    (hz : C.l₀ i S*S.z ≪ₐ R) :
    C.l₀ i S*(S.x*S.eval (grad (C.f i) eX))*S.py -
      scalar tiny (V.height i)*(-S.Q C) ≪ₐ R := by
  have hh := h.lateral hi
  have hb := (hv.l_size hi S).1.mul_right (S.x^(V.height i))
  have hl := (hv.l_size hi S).2.mul_right (S.x^(V.height i))
  rw [div_mul_cancel₀ _ (pow_ne_zero _ h.xp.ne')] at hb hl
  have hz' := (hz.trans (hy.trans hl)).swap
  rw [mul_comm (C.l₀ i S) _] at hz'
  have hs := hz'.cancel (h.weight hv hi).ne'
  have hu := h.toBasic.side_deriv C hv.ready hh.1 hh.2.1 hs
  have he := ((hu.mul_left (C.l₀ i S)).mul_right S.py).trans
    ((hb.mul_right _).trans (S.yp_size.trans hm))
  rw [mul_sub,sub_mul,mul_left_comm _ (scalar tiny _),mul_assoc (scalar tiny _)] at he
  apply he.step
  rw [← mul_sub]
  exact Faint.unit_mul (scalar_size _ _) (h.l_err hv hi ((S.q_small C).trans hm) hz)

lemma l_jacobian (hi : (i,false) ∈ P.roles) (hm : S.mass ≲ₐ R) (hg : P.G S ≲ₐ R)
    (hy : R ≲ₐ S.y) (hz : C.l₀ i S*S.z ≪ₐ R)
    (hq : S.Q C - (scalar tiny (P.B i)*P.G S + T*C.l₀ i S) ≪ₐ R) :
    C.l₀ i S*S.x*S.pay (push (C.vector i) eX) - -S.drive P i T ≪ₐ R := by
  have hu := h.toBasic.majorant (grad_an (C.u_an i) eX)
  have ha : C.l₀ i S*(S.x*S.eval (grad (C.u i) eX))*S.px ≪ₐ R := by
    rw [mul_assoc _ _ S.px,mul_right_comm S.x]
    exact ((h.unit hv hi).bounded _).trans (((same _).mul_bound hu).trans (S.xp_size.trans hm))
  have hf := h.l_axis hv hi hm hy hz
  have he := (P.vertical h.toBasic h.lead hi (h.entry _)).2.1
  have hh := h.grad_x he hz hg
  change C.l₀ i S*(S.x*S.eval (grad (C.g i) eX))*S.pz -
    scalar tiny (((P.a:ℝ)+V.height i)*P.B i)*P.G S ≪ₐ R at hh
  have ht := Faint.unit_mul (scalar_size tiny (V.height i)) hq
  have heq : scalar tiny (((P.a:ℝ)+V.height i)*P.B i) =
      scalar tiny ((P.a:ℝ)*P.B i) + scalar tiny (V.height i)*scalar tiny (P.B i) := by
    rw [add_mul]; rfl
  rw [heq] at hh
  rw [h.toBasic.push_pay,drive]
  convert (((ha.add hf).add hh).sub ht) using 1
  ring
end Report
end Spot
end FastSector

end STLC3
