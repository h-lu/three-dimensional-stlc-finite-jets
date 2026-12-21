/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MarkedDerivative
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


/-- x = σ^(k-1) is the weight of a bracket of order k. -/
structure Level (A : Site U) (K : Ω → Jet) (x : Value U) : Prop where
  size : x ≲ₐ 1
  first : x*A.a K ≲ₐ 1
  second : x*A.b K ≲ₐ 1/A.σ
  frozen : A.change K ≲ₐ A.val K

namespace Marked
variable (h : A.Marked V)
include h

lemma loss : 0 ≤ A.cost V := add_nonneg (abs_nonneg _) (div_nonneg (add_nonneg h.pos.le
    (mul_nonneg h.moving.le (abs_nonneg A.P))) h.lower.le)

lemma weighted_ell (l : A.Level K x) :
    x*A.ell V K ≲ₐ |x*A.val K| + A.cost V := by
  have hc := last (abs_nonneg (x*A.val K)) h.loss
  have hf := Dominated.abs_left.mp (Scale.first (abs_nonneg (x*A.val K)) h.loss)
  have hb {y : Value U} (hy : y ≲ₐ A.toll V) :
      x*A.b K*y ≲ₐ |x*A.val K| + A.cost V := by
    have he := l.second.mul hy
    rw [mul_comm (1/A.σ),mul_one_div] at he
    exact he.trans (h.divided.trans hc)
  have hg : x*A.γ K ≲ₐ |x*A.val K| + A.cost V := by
    change x*((A.val K-A.b K*A.pJ)/A.z) ≲ₐ _
    rw [← mul_div_assoc,mul_sub,← mul_assoc]
    exact (hf.sub (hb (h.tangent.trans h.fee))).over h.unit
  rw [h.valid.ell_tangent,mul_add,mul_add,← mul_assoc,← mul_assoc x (A.b K),
    ← mul_assoc x (A.γ K)]
  exact ((l.first.unit_mul (h.costG.trans hc)).add (hb h.ellJ)).add (hg.mul_bound h.ellZ)

lemma weighted (l : A.Level K x) (hd : A.eD K ≲ₐ 1) :
    x*A.pair V K - x*(A.a V*A.F K) ≲ₐ |x*A.val K| + A.cost V := by
  have hc := last (abs_nonneg (x*A.val K)) h.loss
  have hf := Dominated.abs_left.mp (Scale.first (abs_nonneg (x*A.val K)) h.loss)
  have he := (h.second.unit_mul ((l.frozen.mul_left x).trans hf)).add
    (l.size.unit_mul ((h.c_bound.trans (h.paid.trans hc)).mul_bound hd))
  rw [h.valid.FK]
  convert he.sub (h.weighted_ell l) using 1
  ring

lemma cost_eq : A.cost V =
    A.a V/A.σ*(A.σ*|A.S V|+|A.P|) + A.ξ/A.σ := by
  rw [cost,G_def h.moving,abs_mul,abs_of_pos h.moving,toll]
  have hs := h.lower.ne'
  field_simp
  ring

lemma shift (l : A.Level K x) (hd : A.eD K ≲ₐ 1) :
    x*A.pair V K - A.a V/A.σ*(A.σ*x*A.F K) ≲ₐ
      |x*A.val K| + A.a V/A.σ*(A.σ*|A.S V|+|A.P|) + A.ξ/A.σ := by
  have he := h.weighted l hd
  rw [h.cost_eq,← add_assoc] at he
  convert he using 1
  have hs := h.lower.ne'
  field_simp

end Marked
end Site
end Transport
end STLC3
