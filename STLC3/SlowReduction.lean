/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowAtlas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Turn
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    {M N R : System.Move} {α μ : ℝ} {H : Stage F X X.opposite α M N n n}
    {k : ℕ} {π : State → Plane} {J : State → Projector}
    (f : Family B D F i X univ K) (j : Fin n)

open STLC3.System STLC3.System.Cut Positions
variable {S U : ℝ → Set State} {Z : Axis} {T : ℝ} {R' : System.Move}

variable {f j} {l r : Label m} {w : f.Visit} {u v : Input m} {V W : Field}
open MonotoneChart Tame.Radius

open Singular MonotoneChart.Channel
variable {H₀ A₀ : ℝ → ℝ}

namespace Visit

/-- A local fast/slow comparison on a selected lifted arc. The positive
price bound transfers to the new parameter by a pointwise inequality. -/
def NearFast (w : f.Visit) (L : Atlas F X b) :=
  ∃ (j : FastLabel F X) (u : Bool) (v : ↥X.still) (A H T : ℝ → ℝ),
    (L.box j u).Contest v.val (L.bound j) A H ∧ LocalScale (L.orders j u v) A ∧
    Dial T ∧ ∃ d : ℝ, 0 < d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      (L.box j u).target A H (T s) = w.raised s ∧
      d*w.price s ≤ (L.box j u).margin v.val A H (T s)

def TwoSlow (w : f.Visit) :=
  ∃ u ∈ X.still, ∃ v ∈ X.still, w.Conflict (X.velocity u) (X.velocity v)

end Visit

namespace Scene
variable (G : f.Scene b α μ R k) (L : Atlas F X b)
include G

lemma local_fast (hs : HasStill X R) (he : ¬L.Far w.raised)
    (hl : F.P (X.vertex l 0) ≠ 0) (hv : v ∈ X.still)
    (h : w.WeakConflict (X.vertex l) (X.velocity v)) :
    w.NearFast L := by
  let j : FastLabel F X := ⟨l,hl⟩
  let V : ↥X.still := ⟨v,hv⟩
  obtain ⟨O⟩ := G.offset h.left hl
  obtain ⟨u,ht,hb⟩ := L.cover j _ O
  obtain ⟨hq,d,hd,hw⟩ := G.challenge (L.box j u) hs hv h ht hb
  obtain ⟨A,H,hc,hh⟩ := hq.contest
  refine ⟨j,u,V,A,H,_,hc,?_,ht,d,hd,?_⟩
  · by_contra hn
    exact he ⟨j,u,V,_,A,H,ht,hc,hn,hh.mono fun _ h => h.1⟩
  filter_upwards [hh,hw] with s hh hw
  exact ⟨hh.1,hw.trans_eq hh.2⟩

theorem local_failure (hs : HasStill X R)
    (he : ∀ w : f.Visit, ¬(FastTest F X b w.raised ∨ L.Far w.raised))
    (hn : ¬ f.Common) :
    ∃ w : f.Visit, w.NearFast L ∨ w.TwoSlow := by
  obtain ⟨w,hh⟩ := G.slow_failure (fun w h => he w (.inl h)) hn
  rcases hh with ⟨l,hl,v,hv,h⟩|h
  · exact ⟨w,.inl (G.local_fast L hs (fun h => he w (.inr h)) hl hv h)⟩
  exact ⟨w,.inr h⟩

end Scene
end Hierarchy.Family
end STLC3
