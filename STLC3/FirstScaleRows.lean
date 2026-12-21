/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ShiftedRows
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

/-- First spatial regime of §15 expressed without inverse powers of M. -/
structure FirstScale (A : Site U) (V : Ω → Jet) (M : Value U) : Prop where
  scale : A.σ = 1
  row₁ : M*A.π ≲ₐ 1
  row₂ : M*A.ψ ≲ₐ 1
  price : A.P ≲ₐ M
  live : A.ξ ≲ₐ A.a V*M
  left : A.πK V ≲ₐ 1
  right : A.ψK V ≲ₐ 1

namespace FirstScale
variable (h : A.FirstScale V M)
include h

lemma rows : A.Rows V := by
  constructor
  · exact h.left
  · rw [h.scale,div_one]; exact h.right
  · have he := (h.live.mul_right A.π)
    rw [mul_assoc] at he
    exact he.trans ((same _).mul_bound h.row₁)
  · exact (h.price.mul_right _).trans h.row₁
  · rw [h.scale,div_one]; exact (h.price.mul_right _).trans h.row₂
  left
  have he := h.live.mul_right A.ψ
  rw [mul_assoc] at he
  exact he.trans ((same _).mul_bound h.row₂)

lemma cost (hv : A.a V ≲ₐ 1) : A.ξ ≲ₐ M := h.live.trans (hv.bounded _)

lemma column (g : A.Core) (hv : A.a V ≲ₐ 1) (hw : A.Letter W)
    (hp : A.val W ≲ₐ M) : A.c W * A.πE ≲ₐ 1 := by
  have hh : A.c W ≲ₐ M := by
    rw [A.val_split]
    exact ((hp.sub (hw.first.unit_mul h.price)).sub
      (hw.second.unit_mul (g.tangent.trans (h.cost hv)))).over g.unit
  exact (hh.mul g.πE_bound).trans h.row₁

lemma selected (g : A.Offset V r) (hv : A.a V ≲ₐ 1) : (A.move V r).Rows V :=
  g.rows hv (h.scale.symm ▸ g.step.weak) (by rw [h.scale]; exact one_pos)
    (((h.cost hv).mul_right _).trans h.row₂) h.rows

end FirstScale
end Site
end Transport
end STLC3
