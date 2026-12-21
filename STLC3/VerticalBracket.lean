/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LinearJoint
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

def sideSlope (S : Spot) (P : Pattern C) (i : Label m) :=
  scalar tiny (((P.b:ℝ)-1)*P.B i)*P.G S

namespace Report
variable (h : S.Report P) (hv : P.Valid)
include h hv

lemma v_jacobian (hi : (i,false) ∈ P.roles)
    (hm : S.mass ≲ₐ R) (hg : P.G S ≲ₐ R) (hz : C.l₀ i S*S.z ≪ₐ R) :
    C.l₀ i S*S.y*S.pay (push (C.vector i) eY) - S.sideSlope P i ≪ₐ R := by
  have he := (P.vertical h.toBasic h.lead hi (h.entry _)).2.2
  have hh := h.grad_y he hz hg
  have hu := h.toBasic.majorant (grad_an (C.u_an i) eY)
  have hf := h.toBasic.majorant (grad_an (C.f_an i) eY)
  have hx := ((h.unit hv hi).bounded _).trans (h.narrow.weak.mul_bound hu)
  have hy := ((h.unit hv hi).bounded _).trans ((same S.y).mul_bound hf)
  rw [h.toBasic.push_pay,mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc]
  simp only [mul_assoc _ S.y (S.eval _),sideSlope]
  rw [add_sub_assoc]
  exact (((hx.mul_right _).trans (S.xp_size.trans hm)).add
    ((hy.mul_right _).trans (S.yp_size.trans hm))).add hh

lemma v_pair (hi : (i,false) ∈ P.roles) (hj : (j,false) ∈ P.roles)
    (hn : C.ε < 0)
    (hm : S.mass ≲ₐ R) (hg : P.G S ≲ₐ R) (hy : R ≲ₐ S.y)
    (hz : C.l₀ i S*S.z ≪ₐ R) (hz' : C.l₀ j S*S.z ≪ₐ R) :
    C.l₀ i S*C.l₀ j S*S.pairVs (C.vector i) (C.vector j) - S.sideSlope P j ≪ₐ R := by
  have hi' := h.freeze hv hi hm hg hy hz
  have hj' := h.freeze hv hj hm hg hy hz'
  have hf := h.l_speed hv hi (hz.trans hy)
  rw [C.sign_neg hn,neg_neg,one_mul] at hf
  have ht := hi'.linear hj' (u := 0) (by rw [zero_mul,sub_zero]; exact h.l_drift hv hi)
    (v := 1) (by rw [one_mul]; exact hf.error)
    ((h.unit hv hj).mul_bound (h.toBasic.pay_bound C _ _))
  rw [zero_mul,zero_add,one_mul] at ht
  exact ht.step (h.v_jacobian hv hj hm hg hz')

lemma v_bracket (hi : (i,false) ∈ P.roles) (hj : (j,false) ∈ P.roles)
    (hn : C.ε < 0)
    (hm : S.mass ≲ₐ R) (hg : P.G S ≲ₐ R) (hy : R ≲ₐ S.y)
    (hz : C.l₀ i S*S.z ≪ₐ R) (hz' : C.l₀ j S*S.z ≪ₐ R) :
    C.l₀ i S*C.l₀ j S*S.bracket (C.vector i) (C.vector j) -
      (S.sideSlope P j - S.sideSlope P i) ≪ₐ R := by
  rw [bracket]
  convert (h.v_pair hv hi hj hn hm hg hy hz hz').sub
    (h.v_pair hv hj hi hn hm hg hy hz' hz) using 1
  ring

end Report

end Spot
end FastSector

end STLC3
