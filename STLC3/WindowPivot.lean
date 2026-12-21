/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowField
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
variable {l u h a b c w x y z t s k M L : ℝ} {f g : ℝ → ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type} {U : Ultrafilter α}

variable {W : Field E}

/-- The height and its slope occur separately. The slope is used
only for inequalities along the test curve. -/
structure Search (α E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  p : α × ℝ → E
  H : α → ℝ × ℝ → ℝ
  S : α → ℝ × ℝ → ℝ
  L : α → ℝ × ℝ → ℝ
  R : α → ℝ × ℝ → ℝ
  parameter : ∀ i, Func (fun r => p (i,r))
  height : ∀ i, Func (H i)
  slope : ∀ i, Func (S i)
  left : ∀ i, Func (L i)
  right : ∀ i, Func (R i)

namespace Search
variable (D : Search α E)

def admissible (W : Field E) (U : Ultrafilter α) :=
  ∀ᶠ i in U, ∀ᶠ z in tower tiny tiny,
    W.At (Field.heightAt D.p D.H i z) (D.S i z) (D.L i z) (D.R i z)

def point (z : Grid α × ℝ) :=
  Field.heightAt D.p D.H z.1.1.1 (z.1.1.2+z.2,z.1.2)

structure Pivot (W : Field E) (U : Ultrafilter α) where
  C : Point E → ℝ
  B : E × ℝ → ℝ
  choice : Func C
  best : OnCurves (Centres U) tiny (fun z =>
    W.Good (D.point z) (localize D.S z) (localize D.L z) (localize D.R z) (C (D.point z)))
  repr : HeightBox U D.p D.H (W.lists C) B
  stable : ∀ᶠ i in Centres U, ∀ j, Stable tiny
    (fibre (W.lists C j ∘ cell D.p (observe D.H) B) i)

theorem pivot (h : D.admissible W U) : Nonempty (D.Pivot W U) := by
  obtain ⟨C,hC,hb⟩ := W.choose D.parameter D.height D.slope D.left D.right h
  obtain ⟨B,hB,hh⟩ := strong_box U D.parameter D.height (W.lists_tame hC)
  exact ⟨⟨C,B,hC,hb,hB,hh⟩⟩

variable {D}
namespace Pivot
variable (P : D.Pivot W U)

def base := position D.p P.B

def offset := gap D.p (observe D.H) P.B

def location := cell D.p (observe D.H) P.B

def level := P.C ∘ P.location
def quotient := fun z => W.K (P.location z,P.level z)
def time := fun z => W.f (P.location z,P.level z)
def horizontal := fun z => W.a (P.location z,P.level z)
def stationary := fun z => rowDeriv W.K (P.location z,P.level z)

lemma base_common : CommonForm (Centres U) tiny P.base := P.repr.base
lemma level_common : CommonForm (Centres U) tiny P.level := P.repr.values 0
lemma quotient_common : CommonForm (Centres U) tiny P.quotient := P.repr.values 1
lemma time_common : CommonForm (Centres U) tiny P.time := P.repr.values 2
lemma horizontal_common : CommonForm (Centres U) tiny P.horizontal := P.repr.values 3

lemma central (a : Grid α) : P.location (a,0) = D.point (a,0) := by
  rw [location,cell_zero]
  simp [point,Field.heightAt,param,centre,observe]

lemma actual : ∀ᶠ i in Centres U, ∀ᶠ r in tiny, W.Good (P.location ((i,r),0))
    (localize D.S ((i,r),0)) (localize D.L ((i,r),0)) (localize D.R ((i,r),0))
    (P.level ((i,r),0)) := by
  filter_upwards [P.best] with i hi
  filter_upwards [(box_zero tiny ℝ).eventually hi] with r hr
  simpa only [level,Function.comp_apply,P.central] using hr

lemma critical : OnCurves (Centres U) tiny (fun z => P.stationary z = 0) := by
  filter_upwards [P.stable,P.actual] with i hi ha
  exact (show Stable tiny (fibre P.stationary i) from hi 4).zero
    (ha.mono fun _ hr => hr.2.2.2)

lemma moving : OnCurves (Centres U) tiny (fun z => P.time z ≠ 0) := by
  filter_upwards [P.stable,P.actual] with i hi ha
  have ht : Stable tiny (fibre P.time i) := hi 2
  filter_upwards [ht.comparable,tendsto_fst.eventually ha] with z hz ha
  exact (abs_pos.mp ((half_pos (abs_pos.mpr ha.2.2.1)).trans_le hz.1))

end Pivot
end Search
end Comparison
end STLC3
