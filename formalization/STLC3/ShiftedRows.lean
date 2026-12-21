/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowDenominator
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

namespace Offset
variable (h : A.Offset V r)
include h

lemma factor_unit : 1 ≲ₐ 1+along U r*A.b V := by
  have hd : 1+along U r*A.b V-1 ≪ₐ 1 := by rw [add_sub_cancel_left]; exact h.small
  exact hd.close.2

lemma coeff : along U r*A.a V/(1+along U r*A.b V) ≲ₐ along U r*A.a V :=
  (same _).over h.factor_unit

lemma second_row : (A.move V r).ψ ≲ₐ A.ψ := by
  change mag U (fun i => (1+r i*(A.B i).b (V i))⁻¹ • (A.B i).ψ) ≲ₐ A.ψ
  rw [mag_smul]
  have he : along U (fun i => (1+r i*(A.B i).b (V i))⁻¹) ≲ₐ 1 := by
    rw [show along U (fun i => (1+r i*(A.B i).b (V i))⁻¹) =
      (1+along U r*A.b V)⁻¹ from rfl,← one_div]
    exact (same _).over h.factor_unit
  exact (Dominated.abs_left.mpr he).bounded _

lemma first_row : (A.move V r).π ≲ₐ A.π + |along U r*A.a V| * A.ψ := by
  change mag U (fun i => (A.B i).π - (r i*(A.B i).a (V i)/(1+r i*(A.B i).b (V i))) •
    (A.B i).ψ) ≲ₐ _
  have hp : 0 ≤ A.π := mag_nn ..
  have hs : 0 ≤ |along U r*A.a V| * A.ψ := mul_nonneg (abs_nonneg _) (mag_nn ..)
  refine mag_difference (Scale.first hp hs) ?_
  rw [mag_smul]
  exact ((Dominated.abs_left.mpr (Dominated.abs_right.mpr h.coeff)).mul_right _).trans
    (Scale.last hp hs)

omit h in
lemma coord₁ (W : Ω → Jet) :
    (A.move V r).a W = A.a W - along U r*A.a V/(1+along U r*A.b V)*A.b W :=
  along_eq.mpr (Eventually.of_forall fun _ => Point.move_a ..)

lemma weighted (ha : A.a V ≲ₐ 1) (hr : along U r ≲ₐ A.σ) (hs : 0 < A.σ)
    (hx : x ≲ₐ 1/A.σ) : along U r*A.a V/(1+along U r*A.b V)*x ≲ₐ 1 := by
  have hh := (h.coeff.trans (hr.mul_bound ha)).mul hx
  rwa [mul_div_cancel₀ _ hs.ne'] at hh

lemma level (ha : A.a V ≲ₐ 1) (hr : along U r ≲ₐ A.σ) (hs : 0 < A.σ)
    (hx : x*A.a W ≲ₐ 1) (hy : x*A.b W ≲ₐ 1/A.σ) :
    x*(A.move V r).a W ≲ₐ 1 ∧ x*(A.move V r).b W ≲ₐ 1/A.σ := by
  rw [coord₁,b_shift,mul_sub,mul_left_comm x,mul_div_assoc']
  exact ⟨hx.sub (h.weighted ha hr hs hy),hy.over h.factor_unit⟩

lemma row_product (hπ : x*A.π ≲ₐ y) (hψ : (along U r*A.a V)*(x*A.ψ) ≲ₐ y) :
    x*(A.move V r).π ≲ₐ y := by
  have he := h.first_row.mul_left x
  rw [mul_add,mul_left_comm x _ A.ψ] at he
  exact he.take hπ hψ.abs_mul

lemma rows (ha : A.a V ≲ₐ 1) (hr : along U r ≲ₐ A.σ) (hs : 0 < A.σ)
    (hx : A.ξ*A.ψ ≲ₐ 1) (g : A.Rows V) : (A.move V r).Rows V := by
  let K : Ω → Jet := fun i => ⟨bracket (A.B i).E (V i),0⟩
  have he := h.level (x := 1) (W := K) ha hr hs
    (by rw [one_mul]; exact g.left) (by rw [one_mul]; exact g.right)
  rw [one_mul,one_mul] at he
  refine ⟨he.1,he.2,?_,?_,((h.second_row.mul_left _).trans g.secondRow),?_⟩
  · exact (h.row_product g.priceRow ((h.step.weak.bounded _).mul_bound hx)).trans h.change.close.2
  · apply h.row_product g.firstRow
    have hh := (hr.mul_bound ha).mul g.secondRow
    rwa [mul_div_cancel₀ _ hs.ne'] at hh
  rcases g.extra with hh|hh
  · exact .inl (((h.second_row.mul_left _).trans hh).trans h.change.close.2)
  exact .inr hh

end Offset
end Site
end Transport
end STLC3
