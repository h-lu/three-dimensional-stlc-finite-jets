/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowRow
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

def eval {I J : Type} (T : I → Track) (g : Track → J → ℝ) (z : I × J) :=
  g (T z.1) z.2

/-- Relative estimates in the coordinates of one test curve. -/
structure Panel (V : Ultrafilter β) (T : β → Track) : Prop where
  offset : Stable V (eval T Track.offset)
  position : Stable V (eval T Track.C)
  rate : Stable V (eval T Track.rate)
  speed : Stable V (eval T Track.speed)
  clock : Stable V (eval T Track.clock)
  critical : ∀ᶠ z in box V Pair, (T z.1).grad z.2 = 0
  moving : ∀ᶠ z in box V Pair, (T z.1).clock z.2 ≠ 0

/-- Simultaneous control representations, preceding the choice of
the tested curve. The arbitrary functions A,H are excluded here. -/
structure Joint (U : Ultrafilter α) (V : Ultrafilter β) (Y : α × β → Track) : Prop where
  base : CommonForm U V (eval Y Track.B)
  position : CommonForm U V (eval Y Track.C)
  rate : CommonForm U V (eval Y Track.rate)
  speed : CommonForm U V (eval Y Track.speed)
  clock : CommonForm U V (eval Y Track.clock)

namespace Panel

lemma ref_pack (P : Panel V T) : Pack V (eval T Track.ref) ∧
    Tendsto (eval T Track.ref) (box V ℝ) (𝓝 0) := by
  have he : Relative (fixed V ℝ) Prod.snd (fun z => (T z.1).gap)
      (eval T Track.offset) := P.offset
  exact he.change ((fixedSlide V ℝ).known (fun i => (T i).gap))

lemma lift_ref (P : Panel V T) : ∀ᶠ z in box V ℝ,
    (T z.1).lift (z.2,(T z.1).ref z.2) = (T z.1).H z.2 := by
  obtain ⟨g,_,_,he⟩ := P.offset.factor
  filter_upwards [he] with z hz
  change (T z.1).H z.2 - (T z.1).B z.2 = (T z.1).gap * g z at hz
  unfold Track.lift Track.ref
  dsimp
  rw [hz]
  by_cases h : (T z.1).gap = 0
  · rw [h,zero_mul] at hz
    simp [h,sub_eq_zero.mp hz]
  rw [← hz,mul_add,mul_one,mul_div_cancel₀ _ h]
  ring

lemma nonzero (P : Panel V T) : ∀ᶠ i in V, (T i).F ≠ 0 :=
  (box_zero V Pair).eventually P.moving

lemma normalized (P : Panel V T) :
    Pack V (fun z : β × Pair => (T z.1).clock z.2/(T z.1).F) ∧
    Tendsto (fun z : β × Pair => (T z.1).clock z.2/(T z.1).F) (box V Pair) (𝓝 1) :=
  P.clock.normalized P.nonzero

lemma ratio (P : Panel V T) :
    Pack V (fun z : β × Pair => (T z.1).F/(T z.1).clock z.2) ∧
    Tendsto (fun z : β × Pair => (T z.1).F/(T z.1).clock z.2) (box V Pair) (𝓝 1) := by
  have h := P.normalized
  exact ⟨by simpa only [inv_div] using h.1.inv h.2 one_ne_zero,
    by simpa only [inv_div,inv_one] using h.2.inv₀ one_ne_zero⟩

end Panel
end Comparison
end STLC3
