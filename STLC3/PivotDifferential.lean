/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PivotChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

variable {e : FastLabel F X}

namespace Lens
variable (C : Lens V) (e : FastLabel F X)

def stretch (_ : Lens V) (e : FastLabel F X) :=
  (H.dir V.side).line (X.vertex V.ref 0) / (H.dir V.side).line (X.vertex e 0)

lemma change_first (v : State) :
    (fderiv ℝ (C.pivot e).read 0 v).1 = C.stretch e * (fderiv ℝ C.read 0 v).1 := by
  rw [(C.pivot e).derivative.self_of_nhds,C.derivative.self_of_nhds,
    V.box.longitudinal,(V.pivot e).box.longitudinal]
  let U := H.dir V.side
  change C.ε * (U.line v / U.line (X.vertex e 0)) = U.line (X.vertex V.ref 0) /
    U.line (X.vertex e 0) * (C.ε * (U.line v / U.line (X.vertex V.ref 0)))
  have ha := U.line_ne V.ref
  have hb := U.line_ne e
  field_simp

lemma change_U (i : Label m) : (C.pivot e).U i = C.stretch e * C.U i := by
  have hh := C.change_first e (X.vertex i 0)
  rw [(C.relates_read i).eq.self_of_nhds,C.read_zero,
    ((C.pivot e).relates_read i).eq.self_of_nhds,(C.pivot e).read_zero] at hh
  exact hh

lemma stretch_pos (ha : 0 < C.ε * C.U e) : 0 < C.stretch e := by
  have he := C.change_U e e
  have hn : (C.pivot e).U e = C.ε := congrArg Prod.fst (C.pivot e).ref_vector.self_of_nhds
  rw [hn] at he
  have hh : C.stretch e * (C.ε * C.U e) = 1 := by
    rw [mul_left_comm,← he,C.ε_sq]
  exact pos_of_mul_pos_left (hh.symm ▸ (zero_lt_one (α := ℝ))) ha.le

lemma change_dx : grad (C.cx e) eX 0 = C.stretch e := by
  have he := C.change_derivative e eX
  rw [(C.matrix_change e).self_of_nhds] at he
  exact (congrArg Prod.fst he).trans ((C.change_first e _).trans
    (by rw [C.read_write]; exact mul_one _))

lemma read_across : ∃ z : ℝ, fderiv ℝ C.read 0 (F.horizontal (H.dir V.side).W) =
    (0,C.η,z) := by
  rw [C.derivative.self_of_nhds,V.box.transverse,V.box.longitudinal]
  simp [Direction.line,Crossing.line_eq,Turn.det,mul_comm]

lemma change_dy : grad (C.cy e) eY 0 = 1 := by
  let v := F.horizontal (H.dir V.side).W
  obtain ⟨z,hz⟩ := C.read_across
  obtain ⟨z',hz'⟩ := (C.pivot e).read_across
  have he := C.change_derivative e (fderiv ℝ C.read 0 v)
  have hu := C.write_read.self_of_nhds v
  rw [C.read_zero] at hu
  rw [hu,(C.matrix_change e).self_of_nhds] at he
  change fderiv ℝ C.read 0 v = _ at hz
  change fderiv ℝ (C.pivot e).read 0 v = (0,C.η,z') at hz'
  rw [hz,hz'] at he
  have hh : fderiv ℝ (C.cy e) 0 (0,C.η,z) = C.η := congrArg (fun q : Space => q.2.1) he
  have ht : fderiv ℝ (C.cy e) 0 (0,0,1) = 0 := (C.change_vertical e).2.1
  rw [gradient_eval,ht,zero_mul,zero_add,mul_zero,add_zero] at hh
  exact (mul_left_cancel₀ C.η_ne (hh.trans (mul_one _).symm))

end Lens
end FastSector

end STLC3
