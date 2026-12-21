/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MarkedPairing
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


lemma nab : A.nab V ≲ₐ A.cost V := by
  have h₁ := (h.toCore.theta.mul (h.toCore.πD_bound h.toLetter)).trans h.firstRow
  have h₂ := (h.toCore.theta.mul (h.toCore.ψD_bound h.toLetter)).trans h.secondRow
  have h₃ := h.ellJ.sub (((h.tangent.over h.unit).trans h.fee).mul_bound h.ellZ)
  rw [h.valid.nab]
  apply (((Dominated.neg_left.mpr h.left).add h₁).unit_mul h.costG).add
  have hd := ((Dominated.neg_left.mpr h.right).add h₂).mul h₃
  rw [mul_comm (1/A.σ),mul_one_div] at hd
  exact hd.trans h.divided

lemma end_term : (A.a V*A.F V + A.c V*A.eD V - A.dotB V*A.pJ)/A.z*A.Ee ≲ₐ A.cost V := by
  rw [div_mul_eq_mul_div,sub_mul,add_mul]
  exact (((h.first_pair.mul_bound h.toCore.Ee_bound).add
    (((h.c_bound.trans h.paid).mul_bound h.e_bound).mul_bound h.toCore.Ee_bound)).sub
    (h.dotB_extra.trans h.divided)).over h.unit

lemma transport (hl : mag U L ≲ₐ 1)
    (hk : mag U (fun i => (A.next V H L i).D) ≲ₐ 1) :
    A.dotG V H L - A.a V*A.F (A.next V H L) ≲ₐ A.cost V := by
  have he : A.eD (A.next V H L) ≲ₐ 1 := mag_row h.dual (mag_eval hk h.vertical)
  have ht := ((h.toCore.theta.mul_left (A.a V)).trans h.product).trans h.paid
  have hd := ((h.frozen.sub (h.toCore.theta.mul_bound h.dpZ)).mul_left
    (A.dotB V)).trans (h.dotB_P.trans h.divided)
  rw [h.valid.derivative]
  exact (((((h.nab.sub (ht.mul_bound he)).add
    ((h.c_bound.trans h.paid).mul_bound (h.toCore.curvature_bound hl))).add hd).sub
    ((h.c_bound.trans h.paid).mul_bound (h.toCore.EDe_bound h.toLetter))).add h.end_term)

lemma divided_cost :
    A.cost V / A.a V = |A.S V| + (A.ξ/A.a V + |A.P|)/A.σ := by
  rw [cost,G_def h.moving,abs_mul,abs_of_pos h.moving,toll]
  have ha := h.moving.ne'
  have hs := h.lower.ne'
  field_simp

lemma slope (hl : mag U L ≲ₐ 1)
    (hk : mag U (fun i => (A.next V H L i).D) ≲ₐ 1) :
    A.dotS V H L (fun _ => 0) - A.F (A.next V H L) ≲ₐ
      |A.S V| + (A.ξ/A.a V + |A.P|)/A.σ := by
  have ht := h.relative (w := fun _ => 0) (by simp)
  have hg := h.costG
  rw [G_def h.moving,mul_comm] at hg
  have he := ((h.transport hl hk).sub ((ht.mul_left (A.S V)).trans hg)).right (A.a V)
  rw [h.divided_cost] at he
  rw [S_deriv]
  convert he using 1
  have ha := h.moving.ne'
  field_simp
  ring

lemma flow (hl : mag U L ≲ₐ 1)
    (hk : mag U (fun i => (A.next V H L i).D) ≲ₐ 1) :
    A.dotS V H L (fun _ => 0) ≲ₐ
      |A.S V| + (|A.σ*A.F (A.next V H L)| + A.ξ/A.a V + |A.P|)/A.σ := by
  let f := A.F (A.next V H L)
  have he : A.dotS V H L (fun _ => 0) ≲ₐ |A.S V| + (A.ξ/A.a V + |A.P|)/A.σ + |f| := by
    have hm := add_nonneg (abs_nonneg (A.S V)) (div_nonneg
      (add_nonneg (div_nonneg h.pos.le h.moving.le) (abs_nonneg A.P)) h.lower.le)
    simpa only [f,sub_add_cancel] using ((h.slope hl hk).trans (Scale.first hm (abs_nonneg f))).add
      (Dominated.abs_left.mp (last hm (abs_nonneg f)))
  rw [abs_mul,abs_of_pos h.lower]
  convert he using 1
  dsimp [f]
  have hs := h.lower.ne'
  field_simp
  ring

end Marked
end Site
end Transport
end STLC3
