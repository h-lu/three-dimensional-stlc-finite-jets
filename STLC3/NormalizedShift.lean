/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NormalizedPairing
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

namespace Free
variable (h : A.Free D)
include h


lemma level_c (l : A.Level K x) (hz : x*A.val K ≲ₐ M) (hg : A.gap D/A.σ ≲ₐ M) :
    x*A.c K*D ≲ₐ M := by
  have hp := h.ref_small.trans ((h.toCore.inflate _).trans hg)
  have hj := l.second.mul ((h.tangent.mul_right D).trans h.fee)
  rw [mul_comm (1/A.σ),mul_one_div] at hj
  rw [val_split,← mul_div_assoc,div_mul_eq_mul_div,mul_sub,mul_sub,sub_mul,sub_mul,
    ← mul_assoc x (A.a K),← mul_assoc x (A.b K),mul_assoc (x*A.b K)]
  exact (((hz.mul_bound h.small).sub ((l.first.unit_mul hp).mul_bound h.small)).sub
    (hj.trans hg)).over h.unit

lemma level_ell (v : A.Light V D) (hv : A.val V ≲ₐ A.charge D)
    (l : A.Level K x) (hz : x*A.val K ≲ₐ M) (hf : A.F V ≲ₐ M)
    (hg : A.gap D/A.σ ≲ₐ M) : x*A.ell V K ≲ₐ M := by
  have he := h.ellE v hv hf ((h.toCore.inflate _).trans hg)
  have hj := l.second.mul (h.ellJ v hv)
  rw [mul_comm (1/A.σ),mul_one_div] at hj
  rw [h.valid.ell_eval,mul_add,mul_add,← mul_assoc,← mul_assoc x (A.b K),
    ← mul_assoc x (A.c K)]
  exact ((l.first.unit_mul he).add (hj.trans hg)).add
    (((h.ellZ v).mul_left _).trans (h.level_c l hz hg))

lemma weighted (v : A.Light V D) (hv : A.val V ≲ₐ A.charge D)
    (l : A.Level K x) (hd : A.eD K ≲ₐ D)
    (hz : x*A.val K ≲ₐ M) (hf : A.F V ≲ₐ M) (hg : A.gap D/A.σ ≲ₐ M) :
    x*(A.pair V K + A.eD V*A.val K) - x*(A.a V*A.F K) ≲ₐ M := by
  have hc := h.c_weight v (hv.trans h.fee) h.ref_small h.fee
  have he := (v.second.unit_mul ((l.frozen.mul_left x).trans hz)).add
    (l.size.unit_mul ((hd.mul_left _).trans (hc.trans ((h.toCore.inflate _).trans hg))))
  rw [h.valid.FK]
  convert (he.sub (h.level_ell v hv l hz hf hg)).add ((v.column.trans h.small).unit_mul hz) using 1
  ring

lemma shift (v : A.Light V D) (hv : A.val V ≲ₐ A.charge D)
    (l : A.Level K x) (hd : A.eD K ≲ₐ D) :
    x*(A.pair V K + A.eD V*A.val K) - A.a V/A.σ*(A.σ*x*A.F K) ≲ₐ
      |x*A.val K| + |A.F V| + A.gap D/A.σ := by
  have hn := div_nonneg h.nn.le h.lower.le
  have hc := Scale.first (add_nonneg (abs_nonneg (x*A.val K)) (abs_nonneg (A.F V))) hn
  have hh := last (add_nonneg (abs_nonneg (x*A.val K)) (abs_nonneg (A.F V))) hn
  have hz := Dominated.abs_left.mp (Scale.first (abs_nonneg (x*A.val K)) (abs_nonneg (A.F V)))
  have hf := Dominated.abs_left.mp (last (abs_nonneg (x*A.val K)) (abs_nonneg (A.F V)))
  convert h.weighted v hv l hd (hz.trans hc) (hf.trans hc) hh using 1
  have hs := h.lower.ne'
  field_simp

end Free
end Site
end Transport
end STLC3
