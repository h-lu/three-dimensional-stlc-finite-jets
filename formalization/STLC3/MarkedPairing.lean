/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MarkedVelocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale
variable {Ω : Type} {U : Ultrafilter Ω}

namespace Site
variable {A : Site U} {V W K : Ω → Jet} {H L : Ω → Hess} {j : Ω → State}
    {w r : Ω → ℝ} {x y z₀ M N D : Value U} {k : ℕ}

namespace Marked
variable (h : A.Marked V)
include h


lemma switch (g : A.Active W) :
    A.pair V W - A.a V*A.a W*(A.S W-A.S V) ≲ₐ A.ξ :=
  h.steady.switch h.dpZ g

lemma ellZ : A.ellZ V ≲ₐ 1 := by
  rw [h.valid.ellZ]
  exact (h.e_bound.sub (h.first.mul_bound h.toCore.Ee_bound)).add (h.second.mul_bound h.dpZ)

lemma ellJ : A.ellJ V ≲ₐ A.toll V := by
  rw [h.valid.ellJ]
  exact ((h.rate.trans h.fee).sub ((h.frozen.mul_left _).trans h.product)).sub
    (h.c_bound.mul_bound h.dpZ)

lemma value : A.F V-A.G V ≲ₐ |A.P|+A.ξ := by
  have hp := Dominated.abs_left.mp (Scale.first (abs_nonneg A.P) h.pos.le)
  have hx := last (abs_nonneg A.P) h.pos.le
  have hc := h.c_bound.take hx (h.first.unit_mul (Dominated.abs_left.mpr hp))
  rw [h.valid.formula,show A.F V - (A.F V + A.b V*A.dE + A.c V*A.Ee - A.θ*A.ellZ V) =
    A.θ*A.ellZ V - A.b V*A.dE - A.c V*A.Ee by ring]
  exact (((h.toCore.theta.trans hp).mul_bound h.ellZ).sub
    (h.second.unit_mul (h.frozen.trans hp))).sub (hc.mul_bound h.toCore.Ee_bound)

lemma first_pair : A.a V*A.F V ≲ₐ A.cost V := by
  have he := h.value.mul_left (A.a V)
  rw [mul_add,mul_sub] at he
  have hv := he.take (h.product.mul_abs.trans h.paid) (h.first.unit_mul (h.fee.trans h.paid))
  simpa only [sub_add_cancel] using hv.add (h.first.unit_mul h.costG)

lemma dual_right : A.P*A.ψD V ≲ₐ 1/A.σ :=
  ((h.toCore.ψD_bound h.toLetter).mul_left A.P).trans h.secondRow

lemma dotB_P : A.dotB V*A.P ≲ₐ A.toll V/A.σ := by
  rw [h.valid.actualB,add_mul,mul_right_comm (A.a V),mul_right_comm (A.c V),mul_assoc (A.c V)]
  simpa only [mul_one_div] using (h.product.mul h.right).add (h.c_bound.mul h.dual_right)

lemma dotB_extra : A.dotB V*A.pJ*A.Ee ≲ₐ A.toll V/A.σ := by
  rcases h.extra with he | he
  · have hb : A.dotB V ≲ₐ A.a V/A.σ := by
      have hc := h.c_bound.mul_right A.ψ
      rw [toll,add_mul,mul_assoc] at hc
      have hh : A.c V*A.ψ ≲ₐ A.a V/A.σ :=
        hc.take (he.trans (h.toCore.inflate _))
          (by simpa only [mul_one_div] using h.secondRow.abs_mul.mul_left (A.a V))
      rw [h.valid.actualB]
      exact (by simpa only [mul_one_div] using h.right.mul_left (A.a V) :
        A.a V*A.ψK V ≲ₐ A.a V/A.σ).add
        (((h.toCore.ψD_bound h.toLetter).mul_left _).trans hh)
    have hd := hb.mul (h.tangent.trans h.fee)
    rw [div_mul_eq_mul_div] at hd
    exact (hd.trans ((h.first.bounded _).right _)).mul_bound h.toCore.Ee_bound
  rw [he,mul_zero]
  simp

end Marked
end Site
end Transport
end STLC3
