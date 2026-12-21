/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SpeedSpread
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


lemma Report.grad_x (h : S.Report P₀) {c : ℝ}
    (hk : P₀.Scaled S d (Monom.dx (C.G d.1)) c)
    (hz : C.unit d S*S.z ≪ₐ R) (hg : P₀.G S ≲ₐ R) :
    C.unit d S*(S.x*S.eval (grad (C.g d.1) eX))*S.pz -
      scalar tiny c*P₀.G S ≪ₐ R := by
  have he := (h.toBasic.error_x (C.g_an d.1)).mul_left (C.unit d S)
  rw [mul_sub,mul_left_comm _ S.x S.z] at he
  have ht := he.faint (Faint.unit_mul h.toBasic.small.weak hz)
  have hy := ht.step (Faint.trans hk hg)
  have hf := hy.mul_bound h.toBasic.unit.upper
  have hp := ((scalar_size _ c).unit_mul hg).mul_small h.toBasic.unit.error
  rw [sub_mul] at hf
  rw [mul_sub,mul_one] at hp
  exact hf.step hp

lemma Report.grad_y (h : S.Report P₀) {c : ℝ}
    (hk : P₀.Scaled S d (Monom.dy (C.G d.1)) c)
    (hz : C.unit d S*S.z ≪ₐ R) (hg : P₀.G S ≲ₐ R) :
    C.unit d S*(S.y*S.eval (grad (C.g d.1) eY))*S.pz -
      scalar tiny c*P₀.G S ≪ₐ R := by
  have he := (h.toBasic.error_y (C.g_an d.1)).mul_left (C.unit d S)
  rw [mul_sub,mul_left_comm _ S.y S.z] at he
  have ht := he.faint (Faint.unit_mul h.toBasic.thin.weak hz)
  have hy := ht.step (Faint.trans hk hg)
  have hf := hy.mul_bound h.toBasic.unit.upper
  have hp := ((scalar_size _ c).unit_mul hg).mul_small h.toBasic.unit.error
  rw [sub_mul] at hf
  rw [mul_sub,mul_one] at hp
  exact hf.step hp

end Spot
end FastSector

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

variable {d : Label m × Bool} {P₀ : Pattern C} {a b c : Value tiny}

namespace Charged
variable (h : S.Charged P₀ i false T)
include h


lemma l_side (hm : S.mass ≲ₐ R) (ht : T*C.l₀ i S ≲ₐ R) (hz : S.z ≪ₐ S.x^V.height i) :
    C.l₀ i S*(S.x*S.eval (grad (C.f i) eX))*S.py -
      scalar tiny (V.height i)*(-S.Q C) ≪ₐ R := by
  have hh := h.lateral h.member
  have hb := (((h.valid.l_size h.member S).1.mul_right (S.x^(V.height i))).mul_right S.py)
  rw [div_mul_cancel₀ _ (pow_ne_zero _ h.xp.ne')] at hb
  have hu := (h.toBasic.side_deriv C h.valid.ready hh.1 hh.2.1 hz)
  have he := ((hu.mul_left (C.l₀ i S)).mul_right S.py).trans (hb.trans (S.yp_size.trans hm))
  rw [mul_sub,sub_mul,mul_left_comm _ (scalar tiny _),mul_assoc (scalar tiny _)] at he
  apply he.step
  rw [← mul_sub]
  exact Faint.unit_mul (scalar_size _ _) (h.l_err h.valid h.member ((S.q_small C).trans hm)
    (h.z_err hm ht))

end Charged
end Spot
end FastSector

end STLC3
