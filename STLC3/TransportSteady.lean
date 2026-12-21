/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TransportBounds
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

/-- Fixed fraction. Neither a bound for the frozen derivative of
pE nor control of the second row is needed for these estimates. -/
structure Steady (A : Site U) (V : Ω → Jet) : Prop extends A.Core, A.Active V where
  left : A.πK V ≲ₐ 1
  priceRow : A.ξ*A.π ≲ₐ A.a V
  firstRow : A.P*A.π ≲ₐ 1

lemma Marked.steady (h : A.Marked V) : A.Steady V :=
  ⟨h.toCore,h.toActive,h.left,h.priceRow,h.firstRow⟩

namespace Steady
variable (h : A.Steady V)
include h

lemma control_row : A.c V*A.π ≲ₐ A.a V := by
  apply ((h.toCore.c_bound h.toActive).mul_right A.π).trans
  rw [toll,add_mul,mul_assoc]
  exact h.priceRow.add ((same _).mul_bound h.firstRow.abs_mul)

lemma relative (hw : along U w ≲ₐ 1) : A.dotA V V w ≲ₐ A.a V := by
  rw [h.valid.actual]
  exact (((same _).mul_bound h.left).add
    (((h.toCore.πD_bound h.toLetter).mul_left _).trans h.control_row)).sub
    ((hw.mul_bound h.second).bounded _)

lemma away (hr : along U r ≪ₐ 1) : 1 ≲ₐ 1+along U r*A.b V := by
  have he : 1+along U r*A.b V-1 ≪ₐ 1 := by
    rw [add_sub_cancel_left]
    exact hr.mul_bound h.second
  exact he.close.2

lemma variation (g : A.Letter W) (hg : A.πK W ≲ₐ 1) (hp : A.c W*A.πE ≲ₐ 1)
    (hr : along U r ≪ₐ 1) (hw : along U w ≲ₐ 1)
    (hW : A.alongA V W r j ≲ₐ A.a W) (hV : A.alongA V V r j ≲ₐ A.a V) :
    A.dotA V W w ≲ₐ A.a V + |A.a W| := by
  have ha := Scale.first h.moving.le (abs_nonneg (A.a W))
  have hb := Dominated.abs_left.mp (last h.moving.le (abs_nonneg (A.a W)))
  have ht := (h.away hr).mul_right (A.dotA V W w)
  rw [one_mul] at ht
  apply ht.trans
  rw [h.valid.variation V W r w j]
  have hπ : A.c V*A.πD W ≲ₐ A.a V :=
    ((h.toCore.πD_bound g).mul_left _).trans h.control_row
  have he : (A.a V*A.c W-A.a W*A.c V)*A.πE ≲ₐ A.a V := by
    rw [sub_mul,mul_assoc,mul_assoc]
    exact ((same _).mul_bound hp).sub (g.first.unit_mul
      ((h.toCore.πE_bound.mul_left _).trans h.control_row))
  exact (((((((same _).mul_bound hg).trans ha).add (h.second.unit_mul
    (hW.trans hb))).sub (g.second.unit_mul (hV.trans ha))).add
      (hπ.trans ha)).add (he.trans ha) |>.sub ((hw.mul_bound g.second).unit_mul ha)).add
        ((hr.weak.mul_bound g.second).unit_mul ((h.relative hw).trans ha))

lemma switch (hz : A.dpZ ≲ₐ 1) (g : A.Active W) :
    A.pair V W - A.a V*A.a W*(A.S W-A.S V) ≲ₐ A.ξ := by
  rw [h.valid.switch,G_def h.moving,G_def g.moving]
  have hv := h.toCore.gamma h.toActive
  have hw := h.toCore.gamma g
  have he := (((h.second.unit_mul g.rate).sub (g.second.unit_mul h.rate)).add
    (hv.mul_bound (h.toCore.eD_bound g.toLetter))).sub (hw.mul_bound (h.toCore.eD_bound h.toLetter))
  have hd := ((g.second.unit_mul hv).sub (h.second.unit_mul hw)).mul_bound hz
  convert he.add hd using 1
  ring

end Steady
end Site
end Transport
end STLC3
