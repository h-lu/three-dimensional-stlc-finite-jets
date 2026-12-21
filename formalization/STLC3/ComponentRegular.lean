/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowComponent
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

variable {D : β → Row} {R : Row} {δ η ρ τ C w b k : ℝ}
    {p q : Pair} {r₀ : ℝ → Pair}

variable {M : Pattern} {d : β → ℝ}

variable {rev : Bool} {γ : ℝ}


def Row.clockLine (R : Row) (t x : ℝ) := R.f t (R.H t,x)
def Row.verticalLine (R : Row) (t x : ℝ) := R.g t (R.H t,x)

structure RegularAt (R : Row) (b t : ℝ) : Prop where
  clock : ∀ x : ℝ, |x-R.A t| ≤ b → AnalyticAt ℝ (R.clockLine t) x
  vertical : ∀ x : ℝ, |x-R.A t| ≤ b → AnalyticAt ℝ (R.verticalLine t) x

lemma RegularAt.margin (h : RegularAt R b t) (hx : |x-R.A t| ≤ b) :
    ContinuousAt (R.margin t) x :=
  (continuousAt_const.mul (h.clock _ hx).continuousAt).sub (h.vertical _ hx).continuousAt

lemma RegularAt.component (h : RegularAt R b t) (hb : 0 < b) (hp : 0 < R.d t) :
    SectionAt (R.component b) b t := R.sectionAt hb hp (fun _ hx => h.margin hx)

theorem Region.regular (h : Region V D) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ z in box V ℝ, RegularAt (D z.1) b z.2 := by
  obtain ⟨b,hb,hh⟩ := box_bound
    ((h.offset.regular h.clock).and (h.offset.regular h.vertical))
  refine ⟨b/2,half_pos hb,box_of_bound b hb ?_⟩
  filter_upwards [hh] with i hi t ht
  have ha (x : ℝ) (hx : |x-(D i).A t| ≤ b/2) :=
    hi (t,x-(D i).A t) (by
      rw [Prod.norm_def]
      exact max_lt ht (hx.trans_lt (half_lt_self hb)))
  have he (x : ℝ) : ((D i).H t,x) = (D i).atOffset (t,x-(D i).A t) := by
    simp [Row.atOffset,Row.space,Row.place]
  constructor
  · intro x hx
    exact (ha _ hx).1.comp_of_eq (f := fun y => ((D i).H t,y))
      (analyticAt_const.prod analyticAt_id) (he x)
  intro x hx
  exact (ha _ hx).2.comp_of_eq (f := fun y => ((D i).H t,y))
    (analyticAt_const.prod analyticAt_id) (he x)

structure Slices (V : Ultrafilter β) (D : β → Row) (b : ℝ) : Prop where
  positive : 0 < b
  regular : ∀ᶠ z in box V ℝ, RegularAt (D z.1) b z.2
  sectionAt : ∀ᶠ z in box V ℝ, SectionAt (D z.1) b z.2

lemma Region.slices (h : Region V D) (hp : ∀ᶠ z in box V ℝ, 0 < (D z.1).d z.2) :
    ∃ b : ℝ, Slices V (fun i => (D i).component b) b := by
  obtain ⟨b,hb,hh⟩ := h.regular
  refine ⟨b,hb,?_,?_⟩
  · exact hh.mono fun _ hh => ⟨hh.clock,hh.vertical⟩
  filter_upwards [hh,hp] with z hz hp
  exact hz.component hb hp

end Comparison
end STLC3
