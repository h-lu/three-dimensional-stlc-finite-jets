/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OffsetEstimates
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

lemma well (g : A.Well) : (A.move V r).Well := by
  filter_upwards [g,h.event] with i hi he
  exact Point.move_valid hi he

lemma core (g : A.Core) (hv : A.val V ≲ₐ A.ξ) : (A.move V r).Core := by
  have he : (A.move V r).pJ = A.pJ + along U r*A.val V := by
    apply along_eq.mpr
    refine Eventually.of_forall fun i => ?_
    change (A.B i).p ((A.B i).J + r i • (V i).v) =
      (A.B i).p (A.B i).J + r i * (A.B i).p (V i).v
    rw [map_add,map_smul,smul_eq_mul]
  refine ⟨h.well g.valid,g.unit,g.pos,g.lower,g.upper,g.dual,g.vertical,g.reference,g.linear,?_⟩
  rw [he]
  exact g.tangent.add (h.step.weak.unit_mul hv)

omit h in
lemma b_shift (W : Ω → Jet) :
    (A.move V r).b W = A.b W/(1+along U r*A.b V) :=
  along_eq.mpr (Eventually.of_forall fun _ => Point.move_b ..)

lemma actual_pos : 0 < (A.move V r).a V := (half_pos h.pos).trans_le h.ratio.1

lemma active (g : A.Active V) : (A.move V r).Active V := by
  refine ⟨⟨h.change.close.1.trans g.first,?_,g.derivative⟩,h.actual_pos,g.price,?_⟩
  · rw [b_shift]
    have hd : 1+along U r*A.b V-1 ≪ₐ 1 := by rw [add_sub_cancel_left]; exact h.small
    exact g.second.over hd.close.2
  · have he : (A.move V r).change V = A.change V :=
      along_eq.mpr (Eventually.of_forall fun i => Point.move_price ..)
    rw [he]
    exact g.rate

lemma parameter (g : A.Core) (l : A.Letter V) (hd : mag U (fun i => (A.B i).dp) ≲ₐ 1) :
    mag U (fun i => ((A.move V r).B i).dp) ≲ₐ 1 := by
  have he : mag U (fun i => (A.B i).p.comp (V i).D) ≤
      mag U (fun i => (A.B i).p)*mag U (fun i => (V i).D) :=
    along_le.mpr (Eventually.of_forall fun i => ContinuousLinearMap.opNorm_comp_le _ _)
  apply mag_difference hd
  rw [mag_smul]
  exact (h.step.weak.mul_bound ((below (mag_nn _ _) he).trans
    (g.dual.mul_bound l.derivative))).abs_mul

end Offset
end Site
end Transport
end STLC3
