/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrackControl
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
    {x y z s t c d h m : ℝ}
    {i : α} {r : β} {T : β → Track} {Y : α × β → Track}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Field E} {D : Search α E}
namespace Search.Pivot
variable (P : D.Pivot W U) (A : α → ℝ × ℝ → ℝ)

lemma rate_eq : eval (P.track A) Track.rate = P.quotient := by
  funext z
  rw [eval,Track.rate,Track.point,P.track_lift]
  rfl

lemma speed_eq : eval (P.track A) Track.speed = P.horizontal := by
  funext z
  rw [eval,Track.speed,Track.point,P.track_lift]
  rfl

lemma clock_eq : eval (P.track A) Track.clock = P.time := by
  funext z
  rw [eval,Track.clock,Track.point,P.track_lift]
  rfl

lemma grad_eq : eval (P.track A) Track.grad = P.stationary := by
  funext z
  rw [eval,Track.grad,P.track_lift]
  rfl

theorem joint : Joint (Centres U) tiny (P.track A) where
  base := P.base_common
  position := P.level_common
  rate := by rw [P.rate_eq]; exact P.quotient_common
  speed := by rw [P.speed_eq]; exact P.horizontal_common
  clock := by rw [P.clock_eq]; exact P.time_common

theorem panels : ∀ᶠ i in Centres U, Panel tiny (fun r => P.track A (i,r)) := by
  filter_upwards [P.stable,P.repr.relative,P.critical,P.moving] with i hi ho hc hm
  refine ⟨ho,hi 0,?_,?_,?_,?_,?_⟩
  · change Stable tiny (fibre (eval (P.track A) Track.rate) i)
    rw [P.rate_eq]
    exact hi 1
  · change Stable tiny (fibre (eval (P.track A) Track.speed) i)
    rw [P.speed_eq]
    exact hi 3
  · change Stable tiny (fibre (eval (P.track A) Track.clock) i)
    rw [P.clock_eq]
    exact hi 2
  · change ∀ᶠ z in box tiny Pair, eval (P.track A) Track.grad ((i,z.1),z.2) = 0
    rw [P.grad_eq]
    exact hc
  change ∀ᶠ z in box tiny Pair, eval (P.track A) Track.clock ((i,z.1),z.2) ≠ 0
  rw [P.clock_eq]
  exact hm

lemma curve (i : Grid α) (t : ℝ) :
    P.location (i,t,(P.track A i).ref t) = D.point (i,t) ↔
    (P.track A i).lift (t,(P.track A i).ref t) = (P.track A i).H t := by
  rw [P.track_lift]
  exact ⟨fun h => congrArg Prod.snd h,fun h => Prod.ext rfl h⟩

theorem best_curve (hs : OnCurves (Centres U) tiny (fun z : Grid α × ℝ =>
    deriv (P.track A z.1).H z.2 = localize D.S z)) :
    ∀ᶠ i in Centres U, ∀ᶠ z in box tiny ℝ,
      let Y := P.track A (i,z.1)
      Y.target z.2 ∈ Ioo (Y.lo z.2) (Y.hi z.2) ∧
      Y.fee < Y.toRow.margin z.2 (Y.target z.2) := by
  filter_upwards [P.panels A,P.best,hs] with i hi hb he
  filter_upwards [hi.lift_ref,hb,he] with z hz hb he
  have hl : (P.track A (i,z.1)).target z.2 = P.C (D.point ((i,z.1),z.2)) :=
    congrArg P.C ((P.curve A (i,z.1) z.2).mpr hz)
  dsimp only
  rw [hl,Row.margin,he]
  exact ⟨hb.1,hb.2.1⟩

end Search.Pivot
end Comparison
end STLC3
