/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SignedUnits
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

namespace Report
variable (h : S.Report P₀) (hv : P₀.Valid)
include h hv


lemma d_err (hi : (i,true) ∈ P₀.roles) (hp : S.P C ≲ₐ R) :
    C.d₀ i S*S.vx (C.vector i)*S.px - -S.P C ≪ₐ R := by
  rw [← hv.d_pay hi]
  exact h.toBasic.vx_lead C _ (((hv.d_size hi S).1.mul_right _).trans
    ((S.p_size C).2.trans hp))

lemma l_err (hi : (i,false) ∈ P₀.roles) (hq : S.Q C ≲ₐ R)
    (hz : C.l₀ i S*S.z ≪ₐ R) :
    C.l₀ i S*S.vy (C.vector i)*S.py - -S.Q C ≪ₐ R := by
  rw [← hv.l_pay hi h]
  have hy := (S.q_size C).2.trans hq
  apply h.toBasic.vy_lead C hv.ready _ (((h.unit hv hi).bounded _).trans hy) hz
  apply (((hv.l_size hi S).1.mul_right _).mul_right _).trans
  rw [size,(h.lateral hi).1]
  change S.y/S.x^(V.height i)*S.x^(V.height i)*S.py ≲ₐ R
  rw [div_mul_cancel₀ _ (pow_ne_zero _ h.xp.ne')]
  exact hy

lemma v_minor (hi : (i,false) ∈ P₀.roles) (hp : S.P C ≲ₐ R) :
    C.l₀ i S*S.vx (C.vector i)*S.px ≪ₐ R := by
  have hx := (S.p_size C).2.trans hp
  by_cases hs : X.vertex i 0 = 0
  · rw [mul_assoc]
    exact ((h.unit hv hi).bounded _).trans (((h.toBasic.vx_slow C hs).mul_right _).trans hx)
  rw [mul_right_comm]
  exact ((hv.l_radial hi h hs).mul_right _).trans hx |>.mul_bound (h.toBasic.vx_bound C i)

lemma h_minor (hi : (i,true) ∈ P₀.roles) (hq : S.Q C ≲ₐ R)
    (hz : C.d₀ i S*S.z ≪ₐ R) :
    C.d₀ i S*S.vy (C.vector i)*S.py ≪ₐ R := by
  have hy := (S.q_size C).2.trans hq
  have hs := (((hv.d_size hi S).1.mul_right _).faint (h.horizontal hi).2).mul_right S.py
  have he := h.toBasic.vy_lead C hv.ready i (((h.unit hv hi).bounded _).trans hy) hz
    (hs.weak.trans hy)
  have hh := Faint.unit_mul (scalar_size tiny (C.side i (V.height i))) (hs.trans hy)
  rw [← mul_assoc,mul_left_comm _ (C.d₀ i S)] at hh
  simpa only [Lens.d₀,sub_add_cancel] using he.add hh

lemma l_residual (hi : (i,false) ∈ P₀.roles) (hq : S.Q C ≲ₐ R)
    (hg : P₀.G S ≲ₐ R) (hz : C.l₀ i S*S.z ≪ₐ R) :
    C.l₀ i S*S.pay (C.vector i) -
      (C.l₀ i S*S.vx (C.vector i)*S.px + -S.Q C + scalar tiny (P₀.B i)*P₀.G S) ≪ₐ R := by
  rw [pay,mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc,add_sub_add_comm,
    add_sub_add_left_eq_sub]
  exact (h.l_err hv hi hq hz).add (h.scaled_height hi hg hz)

lemma d_residual (hi : (i,true) ∈ P₀.roles) (hp : S.P C ≲ₐ R)
    (hg : P₀.G S ≲ₐ R) (hy : C.d₀ i S*S.vy (C.vector i)*S.py ≪ₐ R)
    (hz : C.d₀ i S*S.z ≪ₐ R) :
    C.d₀ i S*S.pay (C.vector i) - (-S.P C + scalar tiny (P₀.A i)*P₀.G S) ≪ₐ R := by
  rw [pay,mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc,add_sub_add_comm,
    add_sub_right_comm]
  exact ((h.d_err hv hi hp).add hy).add (h.scaled_height hi hg hz)

end Report
end Spot
end FastSector

end STLC3
