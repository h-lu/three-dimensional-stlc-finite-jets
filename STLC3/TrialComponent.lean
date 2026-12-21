/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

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
variable {B : Trial E} {b : ℝ}

namespace Trial
variable (B : Trial E)


def component (W : Field E) (b : ℝ) : Trial E where
  p := B.p
  A := B.A
  H := B.H
  lo := fun z => ((B.row W z.2).component b).lo z.1
  hi := fun z => ((B.row W z.2).component b).hi z.1
  parameter := B.parameter
  position := B.position
  height := B.height
  left := by
    have hm := (B.margin_tame W).comp
      (Func.fst.prod ((B.position.comp Func.fst).sub Func.snd))
    exact B.position.sub (exitAt_tame hm ((B.height_tame W).div (Func.const 2)) b)
  right := by
    have hm := (B.margin_tame W).comp
      (Func.fst.prod ((B.position.comp Func.fst).add Func.snd))
    exact B.position.add (exitAt_tame hm ((B.height_tame W).div (Func.const 2)) b)

lemma component_row (W : Field E) (b : ℝ) :
    (B.component W b).row W = fun i => (B.row W i).component b := rfl

lemma charged_tame (W : Field E) (s : ℝ) :
    Func (fun i => ((B.row W i).slide s).price) := by
  have he : (fun i => ((B.row W i).slide s).price) =
      fun i => 7/10 * (B.row W i).peak s := by
    funext i
    rw [Row.price,Row.peak,Row.peak]
    simp only [Row.slide_margin,add_zero]
    simp only [add_zero,Row.band,Row.slide]
  rw [he]
  exact (Func.const _).mul ((B.peak_tame W).comp ((Func.const _).prod Func.id))

end Trial

abbrev Extended (E : Type) := (E × ℝ) × ℝ

def Field.original (q : Point (Extended E) × ℝ) : Point E × ℝ :=
  (((q.1.1.1.1.1,q.1.1.1.1.2+q.1.1.2),q.1.2),q.2)

lemma Field.original_tame : Func (Field.original (E := E)) := by
  have hp := Func.fst (E := E × ℝ) (F := ℝ)
  have hb : Func (fun q : Point (Extended E) × ℝ => q.1.1) := Func.fst.comp Func.fst
  have ha := hp.comp (Func.fst.comp hb)
  exact (((Func.fst.comp ha).prod ((Func.snd.comp ha).add
    (Func.snd.comp hb))).prod (Func.snd.comp Func.fst)).prod Func.snd

def Field.extended (W : Field E) : Field (Extended E) where
  a := W.a ∘ original
  f := W.f ∘ original
  g := W.g ∘ original
  fee := Prod.snd
  horizontal := W.horizontal.comp original_tame
  time := W.time.comp original_tame
  height := W.height.comp original_tame
  fixed := Func.snd

namespace Trial
variable (B : Trial E)


def charged (W : Field E) (s : ℝ) : Trial (Extended E) where
  p := fun i => ((B.p i,s),((B.row W i).slide s).price)
  A := fun z => B.A (s+z.1,z.2)
  H := fun z => B.H (s+z.1,z.2)
  lo := fun z => B.lo (s+z.1,z.2)
  hi := fun z => B.hi (s+z.1,z.2)
  parameter := (B.parameter.prod (Func.const _)).prod (B.charged_tame W s)
  position := B.position.comp (((Func.const s).add Func.fst).prod Func.snd)
  height := B.height.comp (((Func.const s).add Func.fst).prod Func.snd)
  left := B.left.comp (((Func.const s).add Func.fst).prod Func.snd)
  right := B.right.comp (((Func.const s).add Func.fst).prod Func.snd)

lemma charged_row (W : Field E) (s : ℝ) :
    (B.charged W s).row W.extended = Row.priced ∘ (slid (B.row W) s) := rfl

end Trial
end Comparison
end STLC3
