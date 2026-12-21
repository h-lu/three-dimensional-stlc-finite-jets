/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TubeMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Coupled
open Tame Tame.Radius MonotoneChart Turn ArcFlow
variable {m n k l j : ℕ} {F : Frame} {X : System m} {u v : Input m}
    {x y z e r q : State} {V W : Field} {a b d c s t : ℝ}
    {Q R U : ℝ → State} {f g h p : ℝ → ℝ} {N : ℝ → Axis}

variable {S : Ground F}

variable {B : Leg S X u} {D : Leg S X v}

variable {p₀ p₁ p₂ p₃ : State} {w : Space}

open Tube STLC3.System System.Cut
variable {α μ : ℝ} {M M' : Move}

/-- A fixed menu excludes every ordered pair on a protected arc.
The ground, speed orders and transverse orders may vary. -/
def Stops (F : Frame) (X : System m) (u v : Input m) (M : Move) :=
  ∀ {α : ℝ} {S : Ground F} {B : Leg S X u} {D : Leg S X v},
    0 ≤ α → Ordered B D → ¬ ArcFlow.Protected F α S.Q S.price (M.many 3)

lemma Stops.mono (h : Stops F X u v M) (hh : ∀ z, M z → M' z) :
    Stops F X u v M' := fun ha ho hp => h ha ho (hp.reduce hh)

theorem stop (F : Frame) (X : System m) (hu : InCube u) (hv : InCube v)
    (h₁ : X.velocity u 0 = 0) (h₂ : X.velocity v 0 = 0) (μ : ℝ) :
    ∃ M, Pieces X F.Z μ M ∧ Stops F X u v M := by
  obtain ⟨P⟩ := model F X hu v
  obtain ⟨M,hM,hh⟩ := Comparison.Field.menu (duo X hu hv h₁ h₂) P.field F.Z μ
  refine ⟨M,hM,?_⟩
  intro α S B D ha ho
  obtain ⟨G⟩ := tube B
  obtain ⟨C⟩ := G.graph
  obtain ⟨U⟩ := sample C
  obtain ⟨c,hc,hd⟩ := D.negative
  have hm := hh (A := U.trial) (valid P U ho hc hd) (embedding P U ho)
  exact hm.conflict (along P U hc) ha

def All (F : Frame) (X : System m) (M : Move) :=
  ∀ u ∈ X.still, ∀ v ∈ X.still, ∀ b, Stops F X (blend u v b) v M

lemma All.mono (h : All F X M) (he : ∀ z, M z → M' z) : All F X M' :=
  fun u hu v hv b => Stops.mono (h u hu v hv b) he

theorem menu (F : Frame) (X : System m) (μ : ℝ) :
    ∃ M, Pieces X F.Z μ M ∧ All F X M := by
  let I := ↥X.still × ↥X.still × Bool
  let P := fun (i : I) M => Stops F X (blend i.1.val i.2.1.val i.2.2) i.2.1.val M
  have hp (i : I) : ∃ M, Pieces X F.Z μ M ∧ P i M := by
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩,b⟩ := i
    cases b
    · exact stop F X hu.2.1 hv.2.1 hu.2.2 hv.2.2 μ
    · exact stop F X (mix_cube hu.2.1 hv.2.1) hv.2.1 (mix_rest hu.2.2 hv.2.2) hv.2.2 μ
  obtain ⟨M,hM,h⟩ := Pieces.gather (P := P) hp (fun _ _ _ hh he => hh.mono he)
  exact ⟨M,hM,fun u hu v hv b => h (⟨u,hu⟩,⟨v,hv⟩,b)⟩

theorem All.excludes (h : All F X M) (hu : u ∈ X.still) (hv : v ∈ X.still)
    (ha : 0 ≤ α) (hs : area F S.axis B.r * area F S.axis D.r < 0) :
    ¬ ArcFlow.Protected F α S.Q S.price (M.many 3) := by
  rcases B.larger_or D with hl|hl
  · obtain ⟨b,A,ho⟩ := B.choose D hl hs
    exact h u hu v hv b ha ho
  obtain ⟨b,A,ho⟩ := D.choose B hl (by rw [mul_comm]; exact hs)
  exact h v hv u hu b ha ho

end Coupled
end STLC3
