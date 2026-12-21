/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ModeDegrees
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
variable {ν m d x y u r : ℝ} {q p : Space} {t : ℕ}

namespace Mode
open Polynomial
variable (A B E : Mode)
variable {s : Set ℝ} {P : Polynomial ℝ} {ι : Type} {M : ι → Mode} {a b c : ι}

def Clear (s : Set ℝ) (P : Polynomial ℝ) :=
  P = 0 ∨ (∀ u ∈ s, 0 < P.eval u) ∨ ∀ u ∈ s, P.eval u < 0

def points (P : Polynomial ℝ) := P.roots.toFinset

lemma points_bound (P : Polynomial ℝ) : (points P).card ≤ P.natDegree :=
  P.roots.toFinset_card_le.trans P.card_roots'

lemma clear_of_avoid (hs : s.OrdConnected) (h : ∀ u ∈ s, u ∉ points P) :
    Clear s P := by
  by_cases hz : P = 0
  · exact .inl hz
  right
  by_cases hp : ∀ u ∈ s, 0 < P.eval u
  · exact .inl hp
  push Not at hp
  obtain ⟨x,hx,hx'⟩ := hp
  right
  intro y hy
  by_contra! he
  obtain ⟨z,hz',h0⟩ := hs.isPreconnected.intermediate_value hx hy
    P.continuous.continuousOn (show (0:ℝ) ∈ Icc (P.eval x) (P.eval y) from ⟨hx',he⟩)
  exact h z hz' (Multiset.mem_toFinset.mpr ((mem_roots hz).mpr h0))

lemma Clear.zero (hp : Clear s P) (hx : x ∈ s) (hz : P.eval x = 0) : P = 0 := by
  rcases hp with hp|hp|hp
  · exact hp
  · exact (hp x hx).ne hz.symm |>.elim
  · exact (hp x hx).ne hz |>.elim

lemma Clear.pos (hp : Clear s P) (hx : x ∈ s) (hz : 0 < P.eval x) (hy : y ∈ s) :
    0 < P.eval y := by
  rcases hp with hp|hp|hp
  · simp [hp] at hz
  · exact hp y hy
  · exact (hz.asymm (hp x hx)).elim

lemma Clear.neg (hp : Clear s P) (hx : x ∈ s) (hz : P.eval x < 0) (hy : y ∈ s) :
    P.eval y < 0 := by
  rcases hp with hp|hp|hp
  · simp [hp] at hz
  · exact (hz.asymm (hp x hx)).elim
  · exact hp y hy

structure Regular (M : ι → Mode) (ν m : ℝ) (s : Set ℝ) : Prop where
  positive : 0 < ν
  sp : ∀ a, Clear s ((M a).speed ν)
  ht : ∀ a, Clear s (M a).G
  gp : ∀ a b, Clear s ((M a).gap (M b) ν)
  fr : ∀ a b, Clear s ((M a).force (M b) ν m)
  tr : ∀ a b c, Clear s ((M a).triple (M b) (M c) ν)
  rs : ∀ a, Clear s ((M a).resonance ν m)

lemma Regular.active (H : Regular M ν m s) (hx : x ∈ s) (ha : 0 < (M a).b ν x)
    (hy : y ∈ s) : 0 < (M a).b ν y := by
  rw [← speed_eval] at ha ⊢
  exact (H.sp a).pos hx ha hy

end Mode
end FastSector

end STLC3
