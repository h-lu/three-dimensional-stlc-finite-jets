/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TransportIdentities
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


/-- Bounds used with either normalization of the covector. -/
structure Core (A : Site U) : Prop where
  valid : A.Well
  unit : 1 ≲ₐ A.z
  pos : 0 < A.ξ
  lower : 0 < A.σ
  upper : A.σ ≤ 1
  dual : mag U (fun i => (A.B i).p) ≲ₐ 1
  vertical : mag U (fun i => (A.B i).e) ≲ₐ 1
  reference : mag U (fun i => (A.B i).E.v) ≲ₐ 1
  linear : mag U (fun i => (A.B i).E.D) ≲ₐ 1
  tangent : A.pJ ≲ₐ A.ξ

structure Letter (A : Site U) (V : Ω → Jet) : Prop where
  first : A.a V ≲ₐ 1
  second : A.b V ≲ₐ 1
  derivative : mag U (fun i => (V i).D) ≲ₐ 1

structure Active (A : Site U) (V : Ω → Jet) : Prop extends A.Letter V where
  moving : 0 < A.a V
  price : A.val V ≲ₐ A.ξ
  rate : A.change V ≲ₐ A.ξ

/-- The common consequences of the two spatial regimes for the
active letter. The final disjunction records exactly where DE is used. -/
structure Marked (A : Site U) (V : Ω → Jet) : Prop extends A.Core, A.Active V where
  parameter : mag U (fun i => (A.B i).dp) ≲ₐ 1
  frozen : A.dE ≲ₐ A.P
  left : A.πK V ≲ₐ 1
  right : A.ψK V ≲ₐ 1/A.σ
  priceRow : A.ξ*A.π ≲ₐ A.a V
  firstRow : A.P*A.π ≲ₐ 1
  secondRow : A.P*A.ψ ≲ₐ 1/A.σ
  extra : A.ξ*A.ψ ≲ₐ A.a V ∨ A.Ee = 0

namespace Core
variable (h : A.Core)
include h

lemma z_ne : A.z ≠ 0 := by
  intro hz
  have e := h.unit
  rw [hz] at e
  exact one_ne_zero e.zero

lemma small : A.σ ≲ₐ 1 := below h.lower.le h.upper

lemma inflate (x : Value U) : x ≲ₐ x/A.σ := by
  have e := h.small.mul_left (x/A.σ)
  rwa [div_mul_cancel₀ _ h.lower.ne',mul_one] at e

lemma bound : A.P ≲ₐ 1 := mag_row h.dual h.reference

lemma theta : A.θ ≲ₐ A.P := (same A.P).over h.unit

lemma U_bound : mag U (fun i => (A.B i).U) ≲ₐ 1 := by
  apply mag_difference h.reference
  rw [mag_smul]
  exact (Dominated.abs_left.mpr (h.theta.trans h.bound)).mul_bound h.vertical

lemma Ee_bound : A.Ee ≲ₐ 1 := mag_row h.dual (mag_eval h.linear h.vertical)

lemma πE_bound : A.πE ≲ₐ A.π := mag_row (same A.π) (mag_eval h.linear h.vertical)

lemma eD_bound (g : A.Letter V) : A.eD V ≲ₐ 1 :=
  mag_row h.dual (mag_eval g.derivative h.vertical)

lemma πD_bound (g : A.Letter V) : A.πD V ≲ₐ A.π :=
  mag_row (same A.π) (mag_eval g.derivative h.vertical)

lemma ψD_bound (g : A.Letter V) : A.ψD V ≲ₐ A.ψ :=
  mag_row (same A.ψ) (mag_eval g.derivative h.vertical)

lemma EDe_bound (g : A.Letter V) : A.EDe V ≲ₐ 1 :=
  mag_row h.dual (mag_eval h.linear (mag_eval g.derivative h.vertical))

lemma curvature_bound (hl : mag U L ≲ₐ 1) : A.curvature L ≲ₐ 1 :=
  mag_row h.dual (mag_eval (mag_eval hl h.vertical) h.U_bound)

lemma gamma (g : A.Active V) : A.γ V ≲ₐ A.ξ :=
  (g.price.sub (g.second.unit_mul h.tangent)).over h.unit

lemma fee (g : A.Active V) : A.ξ ≲ₐ A.toll V := first h.pos.le
  (mul_nonneg g.moving.le (abs_nonneg _))

lemma product (g : A.Active V) : A.a V*A.P ≲ₐ A.toll V := by
  have e := last h.pos.le (mul_nonneg g.moving.le (abs_nonneg A.P))
  simpa only [Dominated,abs_mul,abs_abs,toll] using e

lemma c_bound (g : A.Active V) : A.c V ≲ₐ A.toll V := by
  rw [val_split]
  exact (((g.price.trans (h.fee g)).sub (h.product g)).sub
    ((g.second.unit_mul h.tangent).trans (h.fee g))).over h.unit

end Core
end Site
end Transport
end STLC3
