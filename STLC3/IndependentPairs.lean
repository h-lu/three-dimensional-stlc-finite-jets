/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.IndependentVisit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular
variable {m : ℕ} {X : System m} {i j : Label m} {x y p q : State}
  {a t r z b d u v C M D : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B H h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {A Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {T φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

def IndependentTest (F : Frame) (X : System m) (b : ℝ) (Q : ℝ → State) :=
  ∃ i j, Apart F (X.vertex i 0) (X.vertex j 0) ∧ Opposed F X i j Q b

theorem independent_pairs (ho : F.Oriented X) (hX : X.drift 0 = 0) (hb : 0 ≤ b) :
    Excludes F X (IndependentTest F X b) := by
  let P := fun i j Q => Apart F (X.vertex i 0) (X.vertex j 0) ∧ Opposed F X i j Q b
  have he (i j) : Excludes F X (P i j) := by
    by_cases h : Apart F (X.vertex i 0) (X.vertex j 0)
    · exact (independent_exclusion (ho.fields hX i) (ho.fields hX j) h hb).mono
        fun _ hp => hp.2
    exact ⟨System.Supply.zero X,System.Supply.zero X.opposite,
      Eventually.of_forall fun _ _ _ _ hp => (h hp.1).elim⟩
  exact Excludes.some fun i => Excludes.some (he i)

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

variable {f j}
namespace Scene
variable (A : f.Scene b α μ R k)
include A

open MonotoneChart
variable {w : f.Visit} {l r : Label m}

lemma dependent (h : w.Conflict (X.vertex l) (X.vertex r))
    (he : ¬IndependentTest F X b w.raised) :
    det (F.P (X.vertex l 0)) (F.P (X.vertex r 0)) = 0 := by
  by_contra hn
  have ha : Apart F (X.vertex l 0) (X.vertex r 0) := hn
  exact he ⟨l,r,ha,A.opposed h ha.ne ha.symm.ne⟩

/-- Once both depots carry the selected sources, an actual sign change
in the optimizer must occur between initially dependent fields. -/
theorem remaining (he : ∀ w : f.Visit, ¬IndependentTest F X b w.raised) (hn : ¬ f.Common) :
    ∃ (w : f.Visit) (l r : Label m), w.Conflict (X.vertex l) (X.vertex r) ∧
      det (F.P (X.vertex l 0)) (F.P (X.vertex r 0)) = 0 := by
  obtain ⟨w,l,r,h⟩ := A.conflict hn
  exact ⟨w,l,r,h,A.dependent h (he w)⟩

end Scene
end Hierarchy.Family
end STLC3
