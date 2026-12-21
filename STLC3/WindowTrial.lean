/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowReturn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public import STLC3.FibreDerivative

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation
variable {α β : Type} {U : Ultrafilter α} {V : Ultrafilter β}
    {x y z s t c d m : ℝ}
    {i : α} {r : β} {T : β → Track} {Y : α × β → Track}


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Field E}

/-- A single choice of parameter curve and test graph in a fixed
family. The two extra functions are used for a subsequent search. -/
structure Trial (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  p : ℝ → E
  A : Pair → ℝ
  H : Pair → ℝ
  lo : Pair → ℝ := fun _ => 0
  hi : Pair → ℝ := fun _ => 0
  parameter : Func p
  position : Func A
  height : Func H
  left : Func lo := by exact Func.const _
  right : Func hi := by exact Func.const _

def watch (D : ℝ → Row) (g : Row → ℝ → ℝ) (z : Pair) := g (D z.2) z.1

lemma first_deriv {f : Pair → ℝ} (h : Func f) :
    Func (fun z : Pair => deriv (fun t => f (t,z.2)) z.1) := by
  have hh : Func (fun z : Pair => f (z.2,z.1)) := h.comp (Func.snd.prod Func.fst)
  exact hh.deriv Func.snd Func.fst

namespace Trial
variable (B : Trial E)


def row (W : Field E) (r : ℝ) : Row where
  a t q := W.a (((B.p r,t),q.1),q.2)
  f t q := W.f (((B.p r,t),q.1),q.2)
  g t q := W.g (((B.p r,t),q.1),q.2)
  A t := B.A (t,r)
  H t := B.H (t,r)
  lo t := B.lo (t,r)
  hi t := B.hi (t,r)
  fee := W.fee (B.p r)

def slope (z : Pair) := deriv (fun t => B.H (t,z.2)) z.1

lemma slope_tame : Func B.slope := first_deriv B.height

def point (z : Pair) : Point E := ((B.p z.2,z.1),B.H z)

lemma point_tame : Func B.point :=
  ((B.parameter.comp Func.snd).prod Func.fst).prod B.height

lemma drive_tame (W : Field E) : Func (watch (B.row W) Row.L) := by
  have h := B.point_tame.prod B.position
  exact ((first_deriv B.position).mul (W.time.comp h)).sub (W.horizontal.comp h)

lemma margin_tame (W : Field E) :
    Func (fun z : Pair × ℝ => (B.row W z.1.2).margin z.1.1 z.2) := by
  have h := (B.point_tame.comp (Func.fst (F := ℝ))).prod Func.snd
  exact ((B.slope_tame.comp Func.fst).mul (W.time.comp h)).sub (W.height.comp h)

lemma height_tame (W : Field E) : Func (watch (B.row W) Row.d) :=
  (B.margin_tame W).comp (Func.id.prod B.position)

lemma west_tame (W : Field E) : Func (watch (B.row W) Row.west) := B.left.sub B.position
lemma east_tame (W : Field E) : Func (watch (B.row W) Row.east) := B.right.sub B.position
lemma width_tame (W : Field E) : Func (watch (B.row W) Row.width) := B.right.sub B.left

lemma interval_tame : Rel (fun z : Pair × ℝ => z.2 ∈ Icc (B.lo z.1) (B.hi z.1)) :=
  ((B.left.comp Func.fst).le Func.snd).and (Func.snd.le (B.right.comp Func.fst))

lemma peak_tame (W : Field E) : Func (watch (B.row W) Row.peak) := by
  let P := fun z : Pair × ℝ => ∃ x ∈ Icc (B.lo z.1) (B.hi z.1), (B.row W z.1.2).margin z.1.1 x = z.2
  apply Rel.sup (P := P)
  have h : Func (fun z : (Pair × ℝ) × ℝ => (z.1.1,z.2)) :=
    (Func.fst.comp Func.fst).prod Func.snd
  exact ((B.interval_tame.comp h).and (((B.margin_tame W).comp h).eq (Func.snd.comp Func.fst))).ex

end Trial
end Comparison
end STLC3
