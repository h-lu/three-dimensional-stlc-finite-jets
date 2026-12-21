/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowReduction
public import STLC3.FastBarrier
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


namespace FastMenu
variable {L : Atlas F X b}

def All (L : Atlas F X b) (R : Move) :=
  ∀ j l (v : ↥X.still), Short.Stops (L.box j l) v.val (L.orders j l v) R

lemma All.mono (h : All L R) (he : ∀ z, R z → M z) : All L M :=
  fun j l v => Short.Stops.mono (h j l v) he

theorem exists_of (h : L.Straight) (μ : ℝ) :
    ∃ R, Pieces X F.Z μ R ∧ All L R := by
  let G := FastLabel F X × Bool × ↥X.still
  let P := fun (i : G) R => Short.Stops (L.box i.1 i.2.1) i.2.2.val
    (L.orders i.1 i.2.1 i.2.2) R
  have hp (i : G) : ∃ R, Pieces X F.Z μ R ∧ P i R :=
    Short.stop i.2.2.property.2.1 i.2.2.property.2.2 (h i.1 i.2.1) (L.valid _ _ _) μ
  obtain ⟨R,hR,hp'⟩ := Pieces.gather (P := P) hp (fun _ _ _ hh he => hh.mono he)
  exact ⟨R,hR,fun j l v => hp' (j,l,v)⟩

end FastMenu

namespace Scene
variable (A : f.Scene b α μ R k)
include A

theorem protected_three (w : f.Visit) (hk : 2 ≤ k) :
    ArcFlow.Protected F α w.raised w.price (R.many 3) := by
  have hp := w.protected_arc A.actual A.penalty A.pieces.options_mem A.reserve
  apply hp.restrict
  intro t x y ht h
  have hh : (options X F.Z μ R).many 3 (t,x,y) :=
    Move.many_mono (M := R) (N := options X F.Z μ R) (fun _ hz => Or.inr (Or.inr hz)) _ _ h
  have he : 3 ≤ k+1 := Nat.succ_le_succ hk
  suffices hu : ∀ n : ℕ, 3 ≤ n → (options X F.Z μ R).many n (t,x,y) from hu _ he
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hh
  | succ n _ ih =>
    exact ⟨x,.inr (.inl ((Move.jumps_valid X F.Z μ).hold x t ht)),ih⟩

lemma no_near_fast {L : Atlas F X b} (hk : 2 ≤ k) (ha : 0 ≤ α) (hm : FastMenu.All L R) :
    ¬w.NearFast L := by
  rintro ⟨j,l,v,B,H,T,hc,hl,ht,c,hd,he⟩
  exact hm j l v ha hc hl ht hd he (A.protected_three w hk)

theorem only_slow (L : Atlas F X b) (hk : 2 ≤ k) (ha : 0 ≤ α)
    (hm : FastMenu.All L R) (hs : HasStill X R)
    (he : ∀ w : f.Visit, ¬ (FastTest F X b w.raised ∨ L.Far w.raised))
    (hn : ¬ f.Common) : ∃ w : f.Visit, w.TwoSlow := by
  obtain ⟨w,hw⟩ := A.local_failure L hs he hn
  exact ⟨w,hw.resolve_left (A.no_near_fast hk ha hm)⟩

end Scene
end Hierarchy.Family
end STLC3
