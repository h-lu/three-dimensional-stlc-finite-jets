/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ViewOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace FastSector
open MonotoneChart Turn Crossing
variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
    {u v w : Plane} {q : State} {p r : State → ℝ} {c : ℝ}

variable {U V : Direction F X} {a b : FastLabel F X}

variable {S : Set State}

variable {H : Fan F X} {M : Set (FastLabel F X)}

namespace View
variable (V : View H)
open Fan

open Scale Tame.Preparation
variable {Q : ℝ → State}

variable {k n : ℕ} {I : List (Label m)} {ν : Power}


def FitsLong (i : Label m) (Q : ℝ → State) :=
  (X.vertex i 0 ≠ 0 → V.rad Q * V.size i Q ≪ₐ V.width Q) ∧
  (X.vertex i 0 = 0 → V.size i Q ≲ₐ V.width Q)

def Carrier (i : Label m) (ν : Power) :=
  ∃ k, V.order i = some k ∧ k*ν.d < ν.n ∧
    (X.vertex i 0 ≠ 0 → (k+1)*ν.d ≤ ν.n)

def Horizontal (i : Label m) (Q : ℝ → State) :=
  X.vertex i 0 ≠ 0 ∧ V.rad Q * V.size i Q ≪ₐ V.width Q

def Vertical (i : Label m) (Q : ℝ → State) :=
  (X.vertex i 0 ≠ 0 ∧ V.width Q ≪ₐ V.rad Q * V.size i Q) ∨
  (X.vertex i 0 = 0 ∧ V.width Q ≪ₐ V.size i Q)

def Slow (i : Label m) (Q : ℝ → State) :=
  X.vertex i 0 = 0 ∧ V.size i Q ≪ₐ V.width Q

lemma ref_moving : X.vertex V.ref 0 ≠ 0 :=
  fun he => V.ref.property (by rw [he,map_zero])

lemma ref_horizontal (hr : AxisChoice.Ready F X) (Q : ℝ → State) :
    V.Horizontal V.ref Q := by
  refine ⟨V.ref_moving,?_⟩
  rw [V.size_inf (V.ref_order hr),mul_zero]
  exact no_cost _

end View

namespace Fan
variable {C : Finset Power}

structure Includes (H : Fan F X) (C : Finset Power) : Prop where
  one : Power.nat 1 ∈ C
  low : ∀ (V : View H) (i : Label m) (k : ℕ), V.order i = some k → 0 < k → Power.nat k ∈ C
  high : ∀ (V : View H) (i : Label m) (k : ℕ), V.order i = some k → Power.nat (k+1) ∈ C

lemma Includes.mono {D : Finset Power} (h : H.Includes C) (he : C ⊆ D) : H.Includes D :=
  ⟨he h.one,fun _ _ _ hh hk => he (h.low _ _ _ hh hk),fun _ _ _ hh => he (h.high _ _ _ hh)⟩

theorem tests (H : Fan F X) : ∃ C, H.Includes C ∧ ∀ ν ∈ C, 0 < ν.n := by
  classical
  let f := fun x : View H × Label m × Bool =>
    let k := ((x.1).order x.2.1).getD 0
    Power.nat (if x.2.2 then k+1 else max 1 k)
  let S := (Set.finite_range f).toFinset
  refine ⟨insert (Power.nat 1) S,⟨Finset.mem_insert_self ..,?_,?_⟩,?_⟩
  · intro V i k ho hk
    apply Finset.mem_insert_of_mem
    exact (Set.Finite.mem_toFinset _).mpr ⟨(V,i,false),by simp [f,ho,max_eq_right (show 1 ≤ k from hk)]⟩
  · intro V i k ho
    apply Finset.mem_insert_of_mem
    exact (Set.Finite.mem_toFinset _).mpr ⟨(V,i,true),by simp [f,ho]⟩
  intro ν hν
  rcases Finset.mem_insert.mp hν with rfl|hν
  · exact one_pos
  obtain ⟨x,rfl⟩ := (Set.Finite.mem_toFinset _).mp hν
  simp only [f,Power.nat]
  split <;> omega

end Fan
end FastSector
end STLC3
