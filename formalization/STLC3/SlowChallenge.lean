/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ChannelMinor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular Division
namespace Channel
variable {m : ℕ} {F : Frame} {X : System m} {i : Label m} (D : Channel F X i)
  {v : Input m} (hv : InCube v) {u : Input m} {t s r x z a b c e C L M : ℝ}
  {k n : ℕ} {p : Pair} {w : Space} {Q P : ℝ → State} {A B H T U Z : ℝ → ℝ}

variable {D hv} {δ : ℝ} {S : Space → ℝ}
open Position

/-- Data along an arc where one fast and one slow field
have strictly conflicting projected orientations. -/
structure Challenge (D : Channel F X i) (v : Input m) (C : ℝ) (Q : ℝ → State) : Prop where
  arc : AnalyticAt ℝ Q 0
  start : Q 0 = 0
  time : Dial (D.Y.A ∘ Q)
  bound : ∀ᶠ s in 𝓝[>] (0:ℝ), |D.Y.Z (Q s)| ≤ C * D.Y.A (Q s)
  forward : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < D.jacobian Q (X.velocity v) s
  drop : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < D.surplus Q (X.velocity v) s
  ratio : ∃ M : ℝ, ∀ᶠ s in 𝓝[>] (0:ℝ),
    |D.minor Q (X.velocity v) s| ≤ M * |D.jacobian Q (X.velocity v) s|

def report (A H : ℝ → ℝ) (t : ℝ) := (A t,t,Singular.height H t)
def drive (D : Channel F X i) (v : Input m) (A H : ℝ → ℝ) (t : ℝ) :=
  radial A t / t * D.across v (report A H t) - D.longitudinal v (report A H t)
def margin (D : Channel F X i) (v : Input m) (A H : ℝ → ℝ) (t : ℝ) :=
  D.defect v H (report A H t)
def skew (D : Channel F X i) (v : Input m) (A H : ℝ → ℝ) (t : ℝ) :=
  radial A t / t * D.climb v (report A H t) - speed H t * D.longitudinal v (report A H t)

structure Contest (D : Channel F X i) (v : Input m) (C : ℝ) (A H : ℝ → ℝ) : Prop where
  known : one.known A
  zero : Tendsto A (𝓝[>] 0) (𝓝 0)
  finite : FiniteGerm H
  bound : ∀ᶠ t in 𝓝[>] (0:ℝ), |H t| ≤ C
  forward : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < D.drive v A H t
  drop : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < D.margin v A H t
  ratio : ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ),
    |D.skew v A H t| ≤ M * |D.drive v A H t|

lemma Contest.initial (h : D.Contest v C A H) : D.InitialRate v A H :=
  h.drop.mono fun _ ht => sub_pos.mp ht

lemma Contest.target_limit (h : D.Contest v C A H) :
    Tendsto (D.target A H) (𝓝[>] 0) (𝓝 0) := D.target_limit h.zero h.finite

end Channel
end MonotoneChart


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

variable (L : Channel F X l) {C : ℝ}

namespace Scene
variable (G : f.Scene b α μ R k)
include G

lemma challenge (hs : HasStill X R) (hv : v ∈ X.still)
    (h : w.WeakConflict (X.vertex l) (X.velocity v)) (ha : Dial (L.Y.A ∘ w.raised))
    (hb : ∀ᶠ s in 𝓝[>] (0:ℝ), |L.Y.Z (w.raised s)| ≤ C*L.Y.A (w.raised s)) :
    L.Challenge v C w.raised ∧
      ∃ d : ℝ, 0 < d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), d*w.price s ≤ L.surplus w.raised (X.velocity v) s := by
  obtain ⟨A⟩ := G.arc w
  obtain ⟨d,hd,he⟩ := G.strong_conflict L hs hv h ha
  have h₀ : 0 < (b:ℝ) := G.width
  refine ⟨⟨w.raised_analytic,w.raised_zero,ha,hb,he.mono fun _ h => h.1,?_,
    h.right.minor_bound L A G.actual (X.velocity_analytic v) (by positivity)
      (G.still_transverse hs hv h.right)⟩,d,hd,he.mono fun _ h => h.2⟩
  filter_upwards [he,w.price_pos G.actual] with s he hp
  exact (mul_pos hd hp).trans_le he.2

end Scene
end Hierarchy.Family
end STLC3
