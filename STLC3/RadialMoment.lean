/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.InteriorRate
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

namespace Charged
variable (h : S.Charged P₀ i true T)
include h


lemma y_mass (hq : S.Q C ≲ₐ R) (hg : P₀.G S ≲ₐ R)
    (ht : S.y*(T*S.x) ≪ₐ R) : S.y*S.mass ≪ₐ R := by
  have hu := h.toBasic.thin
  have hy := (hu.bounded _).trans hq
  have hp := h.weighted_p hy ((hu.bounded _).trans hg)
    ((((h.valid.d_size h.member S).1.mul_left _).mul_left _).faint ht)
  rw [S.mass_eq C,mul_add]
  exact hp.mul_abs.add hy.mul_abs

lemma radial_height (hq : S.Q C ≲ₐ R) (hg : P₀.G S ≲ₐ R)
    (ha : P₀.G S ≪ₐ R ∨ P₀.A i = 0) (ht : S.y*(T*S.x) ≪ₐ R) :
    S.x*(S.y*S.eval (grad (C.g i) eY)) ≪ₐ R := by
  have hm := h.y_mass hq hg ht
  have hz : (S.x*S.y)*S.z ≪ₐ R := by
    apply h.toBasic.z_error
    · rw [mul_assoc]
      exact Faint.unit_mul h.toBasic.small.weak hm
    rw [mul_comm S.x,mul_assoc,mul_comm S.x]
    exact ((h.budget.weak.mul_right _).mul_left _).faint ht
  have he := (h.toBasic.error_y (C.g_an i)).mul_left S.x
  rw [mul_sub,← mul_assoc S.x S.y S.z] at he
  have he' : S.x*(S.y*S.eval (grad (C.g i) eY)) - S.x*S.atPlane (Monom.dy (C.G i)) ≪ₐ R :=
    he.faint hz
  have hy := (P₀.horizontal h.toBasic h.lead h.member (h.entry _)).2.2
  have hu : C.d₀ i S*S.atPlane (Monom.dy (C.G i)) ≪ₐ R := by
    rcases ha with ha|ha
    · exact hy.bound.faint ha
    rw [Pattern.Scaled,ha,mul_zero,show scalar tiny 0 = 0 from rfl,zero_mul,sub_zero] at hy
    exact hy.trans hg
  have hh := ((h.valid.d_size h.member S).2.mul_right _).faint hu
  simpa only [sub_add_cancel] using he'.add hh

lemma radial_rate (hv : S.x*S.vy (C.vector i) ≪ₐ S.y)
    (hq : S.Q C ≲ₐ R) (hg : P₀.G S ≲ₐ R)
    (ha : P₀.G S ≪ₐ R ∨ P₀.A i = 0) (ht : S.y*(T*S.x) ≪ₐ R) :
    S.x*S.Yrate (C.vector i) ≪ₐ R := by
  have hm := h.y_mass hq hg ht
  have hy := (S.q_size C).2.trans hq
  have hu := h.toBasic.majorant (grad_an (C.u_an i) eY)
  have hf := h.toBasic.majorant (grad_an (C.f_an i) eY)
  have h₁ : S.x*(S.y*(S.eval (grad (C.u i) eY)*S.px)) ≪ₐ R := by
    rw [mul_left_comm,mul_left_comm S.x,mul_left_comm S.y]
    exact Faint.unit_mul hu ((S.xp_size.mul_left _).faint hm)
  have h₂ : S.x*(S.y*(S.eval (grad (C.f i) eY)*S.py)) ≪ₐ R := by
    rw [mul_left_comm S.y]
    exact (h.toBasic.small.bounded _).trans (hf.unit_mul hy)
  rw [Yrate,h.toBasic.push_pay,mul_sub,← mul_assoc,mul_add,mul_add,mul_add,mul_add,
    ← mul_assoc S.y _ S.pz,← mul_assoc S.x _ S.pz]
  exact ((hv.mul_right _).trans hy).sub ((h₁.add h₂).add
    ((h.radial_height hq hg ha ht).mul_bound h.toBasic.unit.upper))

end Charged
end Spot
end FastSector

end STLC3
