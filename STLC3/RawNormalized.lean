/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.HorizontalRow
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

lemma raw_flow (v : A.Light V D) (g : A.Light W D)
    (hv : A.val V ≲ₐ M) (hw : A.val W ≲ₐ M) (hp : A.P ≲ₐ M)
    (hc : A.charge D ≲ₐ M) (hi : A.F V ≲ₐ M) (hj : A.F W ≲ₐ M) :
    A.pair V W ≲ₐ M := by
  have he := h.remainder v g hv hw hp hc
  have hh := (v.first.unit_mul hj).sub (g.first.unit_mul hi)
  exact sub_add_cancel (A.pair V W) _ ▸ he.add hh

lemma raw_shift (v : A.Light V D) (hv : A.val V ≲ₐ A.charge D)
    (l : A.Level K x) (hd : A.eD K ≲ₐ D) :
    x*A.pair V K - A.a V/A.σ*(A.σ*x*A.F K) ≲ₐ
      |x*A.val K| + |A.F V| + A.gap D/A.σ := by
  have he := h.shift v hv l hd
  have hp := Scale.first (abs_nonneg (x*A.val K)) (abs_nonneg (A.F V))
  have hn := div_nonneg h.nn.le h.lower.le
  have hz := Dominated.abs_left.mp (hp.trans
    (Scale.first (add_nonneg (abs_nonneg _) (abs_nonneg _)) hn))
  convert he.sub ((v.column.trans h.small).unit_mul hz) using 1
  ring

end Free

end Site
end Transport
end STLC3
