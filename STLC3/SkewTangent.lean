/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SkewCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame.Preparation Tame.OnStrip SecondOrder

namespace Skew
variable {L : Axis} {q j t v w : ℝ → State} {V W : Field}
    {r M N : Value tiny} {s : ℝ} {A B : ℝ → Matrix}

def errorSize (L : Axis) (j w : ℝ → State) := mag tiny (fun s => skew L (j s) (w s))

structure Tangent (L : Axis) (j : ℝ → State) (r : Value tiny) : Prop where
  nonzero : r ≠ 0
  size : mag tiny j ≲ₐ r
  axis : r ≲ₐ along tiny (fun s => L (j s))

namespace Tangent
variable (h : Tangent L j r)
include h

lemma pair (hv : mag tiny v ≲ₐ r) (hw : mag tiny w ≲ₐ r)
    (ev : errorSize L j v ≲ₐ M) (ew : errorSize L j w ≲ₐ M) :
    errorSize L v w ≲ₐ M := by
  apply cancel_vector h.axis h.nonzero
  rw [mul_comm]
  conv_lhs =>
    arg 2
    ext s
    rw [Skew.vector]
  exact mag_difference (smul_bound (fixed_row L hv) ew) (smul_bound (fixed_row L hw) ev)

lemma push (ha : mag tiny A ≲ₐ 1) (ew : errorSize L j w ≲ₐ M) :
    mag tiny (fun s => skew L (A s (j s)) (w s) + skew L (j s) (A s (w s))) ≲ₐ M := by
  apply cancel_vector h.axis h.nonzero
  rw [mul_comm]
  simp_rw [Skew.field]
  have hh (x : ℝ → State) {b : Value tiny} (hx : mag tiny x ≲ₐ b) :
      mag tiny (fun s => A s (x s)) ≲ₐ b :=
    (below (mag_nn _ _) (mag_apply _ _ _)).trans (ha.unit_mul hx)
  exact mag_sum (bounded L (hh _ h.size) ew) (bounded L h.size (hh _ ew))

lemma brackets (ht : mag tiny t ≲ₐ r)
    (hv : mag tiny v ≲ₐ r) (hw : mag tiny w ≲ₐ r)
    (ev : errorSize L j v ≲ₐ M) (ew : errorSize L j w ≲ₐ M)
    (ha : mag tiny A ≲ₐ 1) (hb : mag tiny B ≲ₐ 1)
    (dv : mag tiny (fun s => skew L (t s) (v s) + skew L (j s) (A s (j s))) ≲ₐ M)
    (dw : mag tiny (fun s => skew L (t s) (w s) + skew L (j s) (B s (j s))) ≲ₐ M) :
    errorSize L j (fun s => B s (v s) - A s (w s)) ≲ₐ M := by
  apply cancel_vector h.axis h.nonzero
  rw [mul_comm]
  conv_lhs =>
    arg 2
    ext s
    rw [Skew.commutator _ _ (t s)]
  refine mag_sum (mag_difference (mag_difference (smul_bound (fixed_row L hv) dw)
    (smul_bound (fixed_row L hw) dv)) (bounded _ ht (h.pair hv hw ev ew)))
    (bounded _ h.size (mag_difference ?_ ?_))
  · exact (below (mag_nn _ _) (mag_apply _ _ _)).trans (hb.unit_mul ev)
  exact (below (mag_nn _ _) (mag_apply _ _ _)).trans (ha.unit_mul ew)

lemma price (p : ℝ → Axis) (hp : mag tiny p ≲ₐ 1)
    (ht : along tiny (fun s => p s (j s)) ≲ₐ N) (hw : mag tiny w ≲ₐ r)
    (ew : errorSize L j w ≲ₐ r*N) :
    along tiny (fun s => p s (w s)) ≲ₐ N := by
  have hd := mag_clm hp ew
  simp only [skew,map_sub,map_smul,smul_eq_mul,along_sub,along_mul] at hd
  have hh := hd.add ((fixed_row L hw).mul ht)
  rw [sub_add_cancel,mul_comm r N] at hh
  exact ((h.axis.mul_right _).trans hh).swap.cancel (by exact h.nonzero)

end Tangent
end Skew
end Transport
end STLC3
