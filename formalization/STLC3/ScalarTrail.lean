/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ModeTrail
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
open Mode
variable {ι : Type} {M : ι → Mode} {a b : ι} {s : Set ℝ}


def reading (D : Piece) (ν m r : ℝ) : Space := (D.u ν r,D.v ν m r,D.h ν m r)

lemma linked.reading (h : D.linked E) (ν m : ℝ) :
    D.reading ν m 1 = E.reading ν m 0 :=
  Prod.ext (h.u ν) (Prod.ext (h.v ν m) (h.h ν m))

lemma Laws.frozen (h : D.Laws t Y) (hz : D.τ = 0) (ν m : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    D.reading ν m x = D.reading ν m y := by
  obtain ⟨hq,hp⟩ := h.fixed hz hx hy
  rw [reading,reading,u,u,v,v,Piece.h,Piece.h,hq,hp]

lemma Fits.hit (h : D.Fits ν m A) (hr : r ∈ Icc (0:ℝ) 1) :
    A.Hit ν (D.reading ν m r) := h _ hr

structure Route (D : Piece) (M : ι → Mode) (ν m : ℝ) (s : Set ℝ) (a : ι) : Prop where
  reg : Regular M ν m s
  mem : ∀ r ∈ Icc (0:ℝ) 1, D.u ν r ∈ s
  law : D.Scalar ν m
  sol : D.Solves ν m (M a)

namespace Route
variable (R : D.Route M ν m s a)
include R

lemma has (b : ι) (hr : r ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun u => (M a).residual (M b) ν m (D.reading ν m u))
      ((M a).b ν (D.u ν r)^(-m/ν) * ((M a).force (M b) ν m).eval (D.u ν r) *
        deriv (D.u ν) r) r :=
  (M a).weighted_rate (M b) (R.law.du _ hr) (R.law.dv _ hr)
    (R.sol.1 _ hr) (R.sol.2 _ hr) R.reg.positive

lemma constancy (hz : (M a).force (M b) ν m = 0)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    (M a).residual (M b) ν m (D.reading ν m x) =
      (M a).residual (M b) ν m (D.reading ν m y) :=
  constant_on_segment (u := fun u => (M a).residual (M b) ν m (D.reading ν m u))
    (fun _ hr => by simpa [hz] using R.has b hr) hx hy

lemma trail : Trail M ν m a (D.reading ν m 0) (D.reading ν m 1) := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  refine ⟨R.sol.1.hit h₀,R.sol.1.hit h₁,R.sol.2 _ h₀,R.sol.2 _ h₁,
    fun _ h => R.constancy h h₀ h₁,?_,?_⟩
  · intro b h
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun _ hr => (R.has b hr).continuousAt.continuousWithinAt) ?_ h₀ h₁ zero_lt_one
    intro r hr
    have h' := interior_subset hr
    rw [(R.has b h').deriv]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (R.sol.2 _ h') _)
      ((R.reg.fr a b).pos (R.mem _ h₀) h (R.mem _ h'))) (R.law.moving _ h')
  intro b h
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun _ hr => (R.has b hr).continuousAt.continuousWithinAt) ?_ h₀ h₁ zero_lt_one
  intro r hr
  have h' := interior_subset hr
  rw [(R.has b h').deriv]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (R.sol.2 _ h') _)
    ((R.reg.fr a b).neg (R.mem _ h₁) h (R.mem _ h'))) (R.law.moving _ h')

lemma sustain (hz : (M a).force (M b) ν m = 0) (hr : r ∈ Icc (0:ℝ) 1)
    (hb : (M b).Hit ν (D.reading ν m r)) : D.Fits ν m (M b) := by
  intro x hx
  apply ((R.sol.1.hit hx).residual_iff (m := m) (R.sol.2 _ hx)).mp
  rw [R.constancy hz hx hr,(R.sol.1.hit hr).residual hb]

end Route
end Piece
end FastSector

end STLC3
