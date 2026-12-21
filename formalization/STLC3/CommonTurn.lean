/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TubeBarrier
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

namespace Scene
variable (A : f.Scene b α μ R k)
include A

theorem no_two_slow (hk : 2 ≤ k) (ha : 0 ≤ α) (hs : HasStill X R)
    (hm : Coupled.All F X R) : ¬w.TwoSlow := by
  rintro ⟨u,hu,v,hv,h⟩
  obtain ⟨G,L,J,he,hp,hc⟩ := A.strokes hs hu hv h
  apply hm.excludes hu hv ha hc
  rw [he,hp]
  exact A.protected_three w hk

end Scene

/-- The comparison moves needed to force a common orientation. -/
structure TurnMenu (L : Atlas F X b) (R : Move) : Prop where
  still : HasStill X R
  fast : FastMenu.All L R
  slow : Coupled.All F X R

namespace TurnMenu
variable {L : Atlas F X b}

lemma mono (h : TurnMenu L R) (he : ∀ z, R z → M z) : TurnMenu L M :=
  ⟨h.still.mono he,h.fast.mono he,h.slow.mono he⟩

theorem exists_of (h : L.Straight) (μ : ℝ) : ∃ R, Pieces X F.Z μ R ∧ TurnMenu L R := by
  obtain ⟨M,hM,hs⟩ := has_still X F.Z μ
  obtain ⟨N,hN,hf⟩ := FastMenu.exists_of h μ
  obtain ⟨R,hR,hw⟩ := Coupled.menu F X μ
  exact ⟨_,.either hM (.either hN hR),hs.mono (fun _ h => Or.inl h),
    hf.mono (fun _ h => Or.inr (Or.inl h)),hw.mono (fun _ h => Or.inr (Or.inr h))⟩

lemma common (h : TurnMenu L R) (A : f.Scene b α μ R k)
    (hk : 2 ≤ k) (ha : 0 ≤ α)
    (he : ∀ w : f.Visit, ¬ (FastTest F X b w.raised ∨ L.Far w.raised)) : f.Common := by
  by_contra hn
  obtain ⟨w,hw⟩ := A.only_slow L hk ha h.fast h.still he hn
  exact A.no_two_slow hk ha h.still h.slow hw

end TurnMenu

end Hierarchy.Family
end STLC3
