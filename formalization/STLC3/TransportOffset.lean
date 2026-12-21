/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NormalizedShift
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


def normalizeMove (A : Site U) (V : Ω → Jet) (r : Ω → ℝ) : Site U :=
  { A.move V r with B := fun i =>
    { (A.B i).move (V i) (r i) with
      dp := ((A.B i).move (V i) (r i)).dp +
        (r i*(A.B i).p ((V i).D (A.B i).e)) • (A.B i).p } }

structure Offset (A : Site U) (V : Ω → Jet) (r : Ω → ℝ) : Prop where
  pos : 0 < A.a V
  bound : A.b V ≲ₐ 1
  step : along U r ≪ₐ 1

/-- Local extension with the original time derivative on each segment. -/
def Motion (A : Site U) (V : Ω → Jet) (H L : Ω → Hess) (w : Ω → ℝ) :=
  ∀ᶠ i in U, ∃ (B : ℝ → Point) (Q : ℝ → Jet) (t : ℝ), B t = A.B i ∧ Q t = V i ∧
    Point.Along B Q t (w i) (H i) (L i)

namespace Offset
variable (h : A.Offset V r)
include h

lemma small : along U r*A.b V ≪ₐ 1 := h.step.mul_bound h.bound

lemma range : 1/2 < 1+along U r*A.b V ∧ 1+along U r*A.b V < 2 := by
  have hh := h.small.bound 4 zero_le_one
  norm_num only [Nat.cast_ofNat] at hh
  constructor <;> linarith [le_abs_self (along U r*A.b V),neg_le_abs (along U r*A.b V)]

lemma pos_factor : 0 < 1+along U r*A.b V := by linarith [h.range.1]

lemma event : ∀ᶠ i in U, 1+r i*(A.B i).b (V i) ≠ 0 :=
  (along_pos.mp h.pos_factor).mono fun _ hi => hi.ne'

lemma actual : (A.move V r).a V = A.a V/(1+along U r*A.b V) :=
  along_eq.mpr (h.event.mono fun _ hi => Point.move_actual hi)

lemma ratio : (A.move V r).a V ∈ Icc (A.a V/2) (2*A.a V) := by
  rw [h.actual]
  refine ⟨div_le_div_of_nonneg_left h.pos.le h.pos_factor h.range.2.le,?_⟩
  apply le_trans (div_le_div_of_nonneg_left h.pos.le (by norm_num : (0:Value U) < 1/2)
    h.range.1.le)
  exact le_of_eq (by ring)

lemma change : (A.move V r).a V-A.a V ≪ₐ A.a V := by
  have hd : 1+along U r*A.b V-1 ≪ₐ 1 := by simp only [add_sub_cancel_left,h.small]
  have hf : A.a V/(1+along U r*A.b V) ≲ₐ A.a V := (same _).over hd.close.2
  rw [h.actual]
  convert Faint.neg_left.mpr (hf.mul_small h.small) using 1
  have hn := h.pos_factor.ne'
  field_simp
  ring

lemma S : (A.move V r).S V = A.S V :=
  along_eq.mpr (h.event.mono fun _ hi => Point.move_S hi)

lemma derivative (hm : A.Motion V H L w) :
    A.dotS V H L w = (A.move V r).dotS V H L (fun _ => 0) := by
  apply along_eq.mpr
  filter_upwards [hm,h.event,along_pos.mp h.pos] with i hi hn hp
  obtain ⟨B,Q,t,hb,hq,hf⟩ := hi
  have hh := hf.S_invariant (r := r i) (by rw [hb,hq]; exact hp.ne')
    (by rw [hb,hq]; exact hn)
  rw [hb,hq] at hh
  exact hh

end Offset
end Site
end Transport
end STLC3
