/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ModeBracket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open MonotoneChart Transport Transport.Sheet PlaneWeight
variable {ν m d x y r : ℝ} {q p : Space} {t : ℕ}

namespace Piece
variable {D E : Piece} {A B : Mode} {Y W : Space → Space}

def Fits (D : Piece) (ν m : ℝ) (A : Mode) :=
  ∀ r ∈ Icc (0:ℝ) 1, A.constraint ν (D.u ν r) (D.v ν m r) (D.h ν m r) = 0

def Solves (D : Piece) (ν m : ℝ) (A : Mode) :=
  D.Fits ν m A ∧ ∀ r ∈ Icc (0:ℝ) 1, 0 < A.b ν (D.u ν r)

structure Scalar (D : Piece) (ν m : ℝ) : Prop where
  du : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt (D.u ν) (deriv (D.u ν) r) r
  dv : ∀ r ∈ Icc (0:ℝ) 1,
    HasDerivAt (D.v ν m) (-m * D.h ν m r * deriv (D.u ν) r) r
  moving : ∀ r ∈ Icc (0:ℝ) 1, 0 < deriv (D.u ν) r

lemma Laws.scalar (h : D.Laws t Y) (ha : A.Represents t ν m d Y)
    (ht : 0 < D.τ) (hp : ∀ r ∈ Icc (0:ℝ) 1, D.pay Y r = 0)
    (hw : ∀ r ∈ Icc (0:ℝ) 1, 0 < wind ν (D.q r) (Y (D.q r))) :
    D.Scalar ν m ∧ D.Solves ν m A := by
  refine ⟨⟨?_,?_,?_⟩,fun _ hr => h.constraint hr ha (hp _ hr),fun _ hr => h.active hr ha (hw _ hr)⟩
  · intro r hr
    exact (h.angle_rate hr ha).differentiableAt.hasDerivAt
  · intro r hr
    rw [(h.angle_rate hr ha).deriv]
    exact h.value_rate hr ha (hp _ hr)
  intro r hr
  rw [(h.angle_rate hr ha).deriv]
  exact h.advances hr ha (hw _ hr) ht

lemma Scalar.strict (h : D.Scalar ν m) : StrictMonoOn (D.u ν) (Icc (0:ℝ) 1) := by
  exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun r hr => (h.du r hr).continuousAt.continuousWithinAt)
    (fun r hr => h.moving r (interior_subset hr))

lemma linked.u (h : D.linked E) (ν : ℝ) : D.u ν 1 = E.u ν 0 := by rw [Piece.u,h.1]; rfl
lemma linked.v (h : D.linked E) (ν m : ℝ) : D.v ν m 1 = E.v ν m 0 := by rw [Piece.v,h.1,h.2]; rfl
lemma linked.h (h : D.linked E) (ν m : ℝ) : D.h ν m 1 = E.h ν m 0 := by rw [Piece.h,h.1,h.2]; rfl

end Piece
end FastSector

end STLC3
