/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SwitchGain
public import STLC3.LimitedPieces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Visit Tame.Preparation
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c : ℝ}
    {α : Type} {u : Ultrafilter α} {s : α → ℝ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] 
    {f : Family B D F i X univ K} {j k l : Fin n}

open Transport Scale

variable {κ : Type} {N : ℕ} {G : Portion κ N} {r : Fin n}
  {x y : Fin N} {D₀ : ℝ → ℝ}

namespace Drawn
variable (H : Drawn f G r)

open IntervalChain
variable (hr : f.Realizes P Q b c)

include H hr

theorem weak_events (hd : 0 < along tiny D₀)
    (hu : ∀ a, along tiny (G.d a) ≲ₐ along tiny D₀) :
    Events (fun x y => G.Edge x y ∧ 1 ≲ₐ G.speed x 1 ∧ 1 ≲ₐ G.speed y 0 ∧
      ¬max (G.bracket x y) 0 ≲ₐ along tiny G.ξ * along tiny D₀) 3 := by
  intro ι _ _ u v _ ho hp
  let A : ι → Switch ℝ n := fun a => H.choice (hp a).1
  have ha : Switch.Ordered A := fun a b hab => H.order.monotone (ho a b hab)
  have hM : 0 < along tiny (fun s => f.common r s * D₀ s) :=
    mul_pos (along_pos.mpr ((f.common_pos r).filter_mono tiny_le)) hd
  refine Switch.weak_cost hr H.line_analytic H.nonzero hM ha
    (fun a => H.valid (hp a).1) (fun a => H.small_cost (hp a).1 hu) ?_
  intro a hh
  obtain ⟨e,hx,hy,hk⟩ := hp a
  exact hk (H.weak e hx hy hh)

theorem strict_events (hl : f.PriceLaw) :
    Events (fun x y => G.Edge x y ∧ G.costly x y ∧ ¬ G.strict x y) 20 := by
  intro ι _ _ u v _ ho hp
  let A : ι → Switch ℝ n := fun a => H.choice (hp a).1
  have ha : Switch.Ordered A := fun a b hab => H.order.monotone (ho a b hab)
  refine Switch.strict_cost hr hl H.line_analytic H.nonzero ha
    (fun a => H.valid (hp a).1) (fun a => H.price_cost (hp a).1)
    (fun a => H.same_price (hp a).1) (fun a => H.heavy (hp a).1 (hp a).2.1) ?_
  exact fun a hh => (hp a).2.2 (H.strict (hp a).1 hh)

variable {d : ℕ}

theorem marked_events (hl : f.PriceLaw) (hg : G.Geometry d) (hm : G.Marks)
    (hc : ∀ x y : Fin N, x.val+1 = y.val →
      G.l x ∈ G.marked ∨ G.l y ∈ G.marked → G.costly x y) :
    Limited (fun x y => ¬G.good x y) 23 := by
  have hw := H.weak_events hr (D₀ := fun _ => 1) one_pos (fun a => (H.size a).2)
  apply Events.limited
  refine (H.strict_events hr hl).merge hw ?_
  intro x y he h
  have e := hg.edge he
  by_cases hx : G.l x ∈ G.marked ∨ G.l y ∈ G.marked
  · exact .inl ⟨e,hc _ _ he hx,fun hs => h ⟨fun _ => hs,fun ha hb =>
      (hx.elim ha hb).elim⟩⟩
  push Not at hx
  have p : Slot.Range (fun _ => 0) (fun _ => 1) :=
    ⟨Slot.inside_iff.mpr (left_mem_Icc.mpr zero_le_one),
     Slot.inside_iff.mpr (right_mem_Icc.mpr zero_le_one),zero_le_one⟩
  have ha : G.speed x 0 ≲ₐ G.speed x 1 :=
    ((hg.checked x).stable (hg.length _) p p.start p.stop).close.2
  refine .inr ⟨e,(hm.high x hx.1).trans ha,hm.high y hx.2,?_⟩
  rw [along_one,mul_one]
  exact fun hh => h ⟨fun he => (he.elim hx.1 hx.2).elim,fun _ _ => hh⟩

end Drawn
end Hierarchy.Family
end STLC3
