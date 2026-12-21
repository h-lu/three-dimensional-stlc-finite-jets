/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TransportSteady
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


lemma fee : A.ξ ≲ₐ A.toll V := h.toCore.fee h.toActive
lemma product : A.a V*A.P ≲ₐ A.toll V := h.toCore.product h.toActive
lemma c_bound : A.c V ≲ₐ A.toll V := h.toCore.c_bound h.toActive
lemma e_bound : A.eD V ≲ₐ 1 := h.toCore.eD_bound h.toLetter
lemma dpZ : A.dpZ ≲ₐ 1 := mag_row h.parameter h.vertical
lemma paid : A.toll V ≲ₐ A.cost V := by
  have e : 0 ≤ A.toll V := add_nonneg h.pos.le
    (mul_nonneg h.moving.le (abs_nonneg A.P))
  exact (h.toCore.inflate _).trans (last (abs_nonneg _) (div_nonneg e h.lower.le))

lemma costG : A.G V ≲ₐ A.cost V := Dominated.abs_left.mp <|
  first (abs_nonneg _) (div_nonneg (add_nonneg h.pos.le
    (mul_nonneg h.moving.le (abs_nonneg A.P))) h.lower.le)

lemma divided : A.toll V/A.σ ≲ₐ A.cost V :=
  last (abs_nonneg _) (div_nonneg (add_nonneg h.pos.le
    (mul_nonneg h.moving.le (abs_nonneg A.P))) h.lower.le)

lemma control_row : A.c V*A.π ≲ₐ A.a V :=
  h.steady.control_row

lemma relative (hw : along U w ≲ₐ 1) : A.dotA V V w ≲ₐ A.a V :=
  h.steady.relative hw

lemma away (hr : along U r ≪ₐ 1) : 1 ≲ₐ 1+along U r*A.b V :=
  h.steady.away hr

lemma variation (g : A.Letter W) (hg : A.πK W ≲ₐ 1) (hp : A.c W*A.πE ≲ₐ 1)
    (hr : along U r ≪ₐ 1) (hw : along U w ≲ₐ 1)
    (hW : A.alongA V W r j ≲ₐ A.a W) (hV : A.alongA V V r j ≲ₐ A.a V) :
    A.dotA V W w ≲ₐ A.a V + |A.a W| :=
  h.steady.variation g hg hp hr hw hW hV

end Marked
end Site
end Transport
end STLC3
