/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MarkedShift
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


/-- Estimates for the normalized row. D is the largest time unit.
No bound on the full derivative of the row or on J is imposed. -/
structure Free (A : Site U) (D : Value U) : Prop extends A.Core where
  dp : A.dpZ = 0
  positive : 0 < D
  small : D ≲ₐ 1
  frozen : A.dE ≲ₐ A.P
  ref_e : A.Ee ≲ₐ D

structure Light (A : Site U) (V : Ω → Jet) (D : Value U) : Prop extends A.Letter V where
  frozen : A.change V ≲ₐ A.val V
  column : A.eD V ≲ₐ D

def charge (A : Site U) (D : Value U) := A.ξ*D
def gap (A : Site U) (D : Value U) := |A.P| + A.charge D

namespace Free
variable (h : A.Free D)
include h

lemma cost : 0 < A.charge D := mul_pos h.pos h.positive
lemma nn : 0 < A.gap D := add_pos_of_nonneg_of_pos (abs_nonneg _) h.cost
lemma ref_small : A.P ≲ₐ A.gap D :=
  Dominated.abs_left.mp (Scale.first (abs_nonneg _) h.cost.le)
lemma fee : A.charge D ≲ₐ A.gap D := last (abs_nonneg _) h.cost.le

lemma c_weight (v : A.Light V D) (hv : A.val V ≲ₐ M) (hp : A.P ≲ₐ M)
    (hc : A.charge D ≲ₐ M) : A.c V*D ≲ₐ M := by
  rw [val_split,div_mul_eq_mul_div,sub_mul,sub_mul,mul_assoc (A.b V)]
  exact (((hv.mul_bound h.small).sub ((v.first.unit_mul hp).mul_bound h.small)).sub
    (v.second.unit_mul ((h.tangent.mul_right D).trans hc))).over h.unit

lemma remainder (v : A.Light V D) (g : A.Light W D)
    (hv : A.val V ≲ₐ M) (hw : A.val W ≲ₐ M) (hp : A.P ≲ₐ M)
    (hc : A.charge D ≲ₐ M) :
    A.pair V W - (A.a V*A.F W-A.a W*A.F V) ≲ₐ M := by
  have hi := h.c_weight v hv hp hc
  have hj := h.c_weight g hw hp hc
  have he := (v.second.unit_mul (g.frozen.trans hw)).sub (g.second.unit_mul (v.frozen.trans hv))
  have hf := ((v.first.mul_bound g.second).sub (g.first.mul_bound v.second)).unit_mul
    (h.frozen.trans hp)
  have ht : (A.a V*A.c W-A.a W*A.c V)*A.Ee ≲ₐ M := by
    rw [sub_mul,mul_assoc,mul_assoc]
    exact (v.first.unit_mul ((h.ref_e.mul_left _).trans hj)).sub
      (g.first.unit_mul ((h.ref_e.mul_left _).trans hi))
  rw [h.valid.normalized h.dp]
  convert ((((he.add hf).add ((g.column.mul_left _).trans hi)).sub
    ((v.column.mul_left _).trans hj)).add ht) using 1
  ring

lemma switch (v : A.Light V D) (g : A.Light W D)
    (hv : A.val V ≲ₐ A.charge D) (hw : A.val W ≲ₐ A.charge D) :
    A.pair V W - (A.a V*A.F W-A.a W*A.F V) ≲ₐ A.gap D :=
  h.remainder v g (hv.trans h.fee) (hw.trans h.fee) h.ref_small h.fee

lemma flow (v : A.Light V D) (g : A.Light W D)
    (hv : A.val V ≲ₐ M) (hw : A.val W ≲ₐ M) (hp : A.P ≲ₐ M)
    (hc : A.charge D ≲ₐ M) (hi : A.F V ≲ₐ M) (hj : A.F W ≲ₐ M) :
    A.pair V W + A.eD V*A.val W ≲ₐ M := by
  have he := h.remainder v g hv hw hp hc
  have hh := (v.first.unit_mul hj).sub (g.first.unit_mul hi)
  rw [← sub_add_cancel (A.pair V W) (A.a V*A.F W-A.a W*A.F V)]
  exact (he.add hh).add ((v.column.trans h.small).unit_mul hw)

lemma ellE (v : A.Light V D) (hv : A.val V ≲ₐ A.charge D)
    (hf : A.F V ≲ₐ M) (hg : A.gap D ≲ₐ M) : A.ellE V ≲ₐ M := by
  rw [h.valid.ellE]
  have he := h.c_weight v (hv.trans h.fee) h.ref_small h.fee
  exact (hf.add (v.second.unit_mul (h.frozen.trans (h.ref_small.trans hg)))).add
    ((h.ref_e.mul_left _).trans (he.trans hg))

lemma ellJ (v : A.Light V D) (hv : A.val V ≲ₐ A.charge D) :
    A.ellJ V ≲ₐ A.gap D := by
  rw [h.valid.ellJ,h.dp,mul_zero,sub_zero]
  exact (v.frozen.trans (hv.trans h.fee)).sub (v.first.unit_mul (h.frozen.trans h.ref_small))

lemma ellZ (v : A.Light V D) : A.ellZ V ≲ₐ D := by
  rw [h.valid.ellZ,h.dp,mul_zero,add_zero]
  exact v.column.sub (v.first.unit_mul h.ref_e)

end Free
end Site
end Transport
end STLC3
