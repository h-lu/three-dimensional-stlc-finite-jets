/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotVertical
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


lemma Offset.letter (h : A.Offset V r) (hv : A.Letter V) (g : A.Letter W) :
    (A.move V r).Letter W := by
  have ha : (A.move V r).a W = A.a W -
      along U r*A.a V/(1+along U r*A.b V)*A.b W :=
    along_eq.mpr (Eventually.of_forall fun _ => Point.move_a ..)
  have hd : 1+along U r*A.b V-1 ≪ₐ 1 := by rw [add_sub_cancel_left]; exact h.small
  refine ⟨?_,?_,g.derivative⟩
  · rw [ha]
    exact g.first.sub (((h.step.weak.mul_bound hv.first).over hd.close.2).mul_bound g.second)
  rw [Offset.b_shift]
  exact g.second.over hd.close.2

end Site
end Transport

namespace Transport
open Scale Tame Tame.Radius Tame.Preparation SecondOrder Sheet

namespace Slot
variable {B : Slot} {u t : ℝ → ℝ} {W : Field} {s v : ℝ} {k : ℕ}

variable {D M : Value tiny}

namespace Unmarked
variable (h : B.Unmarked u D)
include h


lemma other (hw : AnalyticAt ℝ W 0)
    (g : (B.atArc u).Letter (B.sample W t u)) (hd : (B.atArc u).eD (B.sample W t u) ≲ₐ D) :
    (B.moved u).clear.Light (B.sample W t u) D :=
  h.shifted.light h.vertical (h.offset.letter h.letter g) (h.toRegular.freeze t hw) hd

lemma level (hw : AnalyticAt ℝ W 0) (l : B.Level u W t k) :
    (B.moved u).clear.Level (B.probe W t (k+1) u) ((B.atArc u).σ^k) :=
  h.shifted.clear_level h.vertical
    ⟨below (pow_nonneg h.core.lower.le _) (pow_le_one₀ h.core.lower.le h.core.upper),
      l.first,l.second,h.toRegular.freeze_ad t (k+1) hw⟩

lemma flow (hw : AnalyticAt ℝ W 0)
    (g : (B.atArc u).Letter (B.sample W t u)) (hd : (B.atArc u).eD (B.sample W t u) ≲ₐ D)
    (hz : (B.atArc u).charge D ≲ₐ M) (hp : (B.atArc u).P ≲ₐ M)
    (hr : (B.atArc u).val (B.sample W t u) ≲ₐ M)
    (hx : (B.atArc u).F (B.active u) ≲ₐ M)
    (hy : (B.atArc u).F (B.sample W t u) ≲ₐ M) :
    (B.atArc u).pair (B.active u) (B.sample W t u) ≲ₐ M :=
  h.free.raw_flow h.light (h.other hw g hd) (h.paid.trans hz) hr hp hz hx hy

lemma shift (hw : AnalyticAt ℝ W 0) (l : B.Level u W t k)
    (hd : (B.atArc u).eD (B.probe W t (k+1) u) ≲ₐ D) :
    (B.atArc u).σ^k*(B.atArc u).pair (B.active u) (B.probe W t (k+1) u) -
      (B.moved u).a (B.active u)/(B.atArc u).σ*((B.atArc u).σ^(k+1)*
        (B.atArc u).val (B.probe W t (k+2) u)) ≲ₐ
      |(B.atArc u).σ^k*(B.atArc u).val (B.probe W t (k+1) u)| +
        |(B.atArc u).F (B.active u)| + (B.atArc u).gap D/(B.atArc u).σ := by
  rw [pow_succ',← B.probe_step u W t (k+1)]
  exact h.free.raw_shift h.light h.paid (h.level hw l) hd

end Unmarked
end Slot
end Transport
end STLC3
