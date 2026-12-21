/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RadialTrace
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

lemma narrow_height (hz : S.z ≲ₐ R) (hg : S.x*S.atPlane (C.G i) ≪ₐ R) :
    S.x*S.vz (C.vector i) ≪ₐ R := by
  have hu := ((h.toBasic.trace_error (C.g_an i)).mul_left S.x).faint
    ((h.toBasic.small.bounded _).trans hz)
  rw [mul_sub] at hu
  exact hu.resume hg

lemma narrow_rate (hv : S.x*S.vy (C.vector i) ≪ₐ S.y) (hy : S.Yp ≲ₐ R)
    (hz : S.z ≲ₐ R) (hg : S.x*S.atPlane (C.G i) ≪ₐ R) (ht : T*S.x ≪ₐ R) :
    S.x*S.Yrate (C.vector i) ≪ₐ R := by
  have hx := h.individual_radius hv hy (h.narrow_height hz hg) ht
  have hu := h.toBasic.majorant (grad_an (C.u_an i) eY)
  have hf := h.toBasic.majorant (grad_an (C.f_an i) eY)
  have h₁ : S.x*(S.y*(S.eval (grad (C.u i) eY)*S.px)) ≪ₐ R := by
    rw [mul_left_comm,mul_left_comm S.x,mul_left_comm S.y]
    exact Faint.unit_mul hu (Faint.unit_mul h.toBasic.thin.weak hx)
  have h₂ : S.x*(S.y*(S.eval (grad (C.f i) eY)*S.py)) ≪ₐ R := by
    rw [mul_left_comm S.y]
    exact (h.toBasic.small.bounded _).trans (hf.unit_mul hy)
  have h₃ : S.x*(S.y*S.eval (grad (C.g i) eY)) ≪ₐ R := by
    have he := (h.toBasic.error_y (C.g_an i)).mul_left S.x
    rw [mul_sub] at he
    exact (he.faint (Faint.unit_mul h.toBasic.small.weak
      ((h.toBasic.thin.bounded _).trans hz))).resume
        ((((h.regular i).control h.toBasic).2.2.mul_left _).faint hg)
  rw [Yrate,h.toBasic.push_pay,mul_sub,← mul_assoc,mul_add,mul_add,mul_add,mul_add,
    ← mul_assoc S.y _ S.pz,← mul_assoc S.x _ S.pz]
  exact ((hv.mul_right _).trans hy).sub ((h₁.add h₂).add (h₃.mul_bound h.toBasic.unit.upper))

end Charged

structure Holding (S : Spot) (R : Value tiny) : Prop where
  row : S.Xp ≪ₐ R
  col : S.Yp ≲ₐ R
  level : S.z ≲ₐ R

lemma Holding.bound (h : S.Holding R) : S.mass ≲ₐ R :=
  (Dominated.abs_left.mpr h.row.weak).add (Dominated.abs_left.mpr h.col)

structure Carry (S D : Spot) (R : Value tiny) : Prop where
  finish : D.Holding R
  col : D.Yp-S.Yp ≪ₐ R
  level : D.z-S.z ≪ₐ R

lemma Carry.trans (h : S.Carry D R) (g : D.Carry E R) : S.Carry E R :=
  ⟨g.finish,g.col.step h.col,g.level.step h.level⟩

lemma Carry.q (h : S.Carry D R) (C : Lens V) : D.Q C - S.Q C ≪ₐ R := by
  rw [Q,Q,← mul_sub]
  exact Faint.unit_mul (scalar_size _ _) h.col

end Spot
end FastSector

end STLC3
