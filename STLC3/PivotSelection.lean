/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PivotList
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

namespace Node
variable {h : f.Node a I} {V : View H} {C : Lens V} {ν : Power}
variable {w : PlaneWeight} {ρ : ℝ} {t A₀ L : ℕ} {p : Fin B} {d : Label m}
open Taylor Transport.FlowWord
open MonotoneChart PlaneWeight
variable {j' y : Fin n}
variable {Ξ : Finset Power} 

open FastSector.Monom
variable {P : FastSector.Pattern C} {Ω : Set (Label m × Bool)} {Q : ℝ → State}

variable {c e o w₀ : ℕ} {τ : Bool}


variable {d₀ : FastLabel F X} {S : Spot} {C' : Lens V} {V' : View H}

structure Tested (h : f.Node a I) (V : View H) (Ξ : Finset Power) (l r : ℕ) : Prop where
  stable : h.Stable V Ξ l r
  between : h.BetweenPowers V Ξ l r
  pairs : H.pivotPowers ⊆ Ξ
  traces : H.tracePowers ⊆ Ξ
  axes : H.Includes Ξ

namespace Tested
variable (U : h.Tested V Ξ l r)
include U

lemma distinct (hq : h.Inside l r Q) (hx : V.rad Q = S.x) (hy : V.width Q = S.y) :
    S.Distinct Ξ := by
  intro a b ht hh
  obtain ⟨e,he,ha⟩ := U.stable.monomial U.between ht ⟨a,by simp⟩
  have hu := ha _ hq
  rw [hx,hy] at hu
  have hp := U.stable.rad_pos hq
  have hw := U.stable.width_pos hq
  rw [hx] at hp
  rw [hy] at hw
  rcases (show e = a ∨ e = b by simpa using he.1) with rfl|rfl
  · by_contra hn
    exact (hu.2 _ (by simp : b ∈ ({e,b} : Set _)) (Ne.symm hn)).not_ge (val_pos e hp hw).ne' hh.1
  by_contra hn
  exact (hu.2 _ (by simp : a ∈ ({a,e} : Set _)) hn).not_ge (val_pos e hp hw).ne' hh.2

lemma front {u₀ : ℝ × ℝ → ℝ} (ht : tests (support u₀) ⊆ Ξ)
    (hq : h.Inside l r Q) (hx : V.rad Q ≍ₐ S.x) (hy : V.width Q ≍ₐ S.y) : S.FrontTerm u₀ := by
  intro hn
  obtain ⟨e,he,ha⟩ := U.stable.monomial U.between ht hn
  exact ⟨e,he,(ha _ hq).congr hx hy⟩

lemma pattern (C' : Lens V') (Ω : Set (Label m × Bool)) :
    ∃ P' : FastSector.Pattern C', P'.roles = Ω ∧
      ∀ Q, h.Inside l r Q → P'.Leads (V.rad Q) (V.width Q) := by
  by_cases he : (C'.joint Ω).Nonempty
  · obtain ⟨e,hm,hh⟩ := U.stable.monomial U.between ((C'.joint_subset _).trans U.traces) he
    exact ⟨⟨_,e,.inl hm⟩,rfl,fun _ hq => .inl (hh _ hq)⟩
  exact ⟨⟨_,0,.inr ⟨rfl,he⟩⟩,rfl,fun _ _ => .inr he⟩

lemma side_split (i : Label m) (V' : View H)
    (hq : h.Inside l r Q) (hx : V.rad Q = S.x) (hy : V.width Q = S.y) :
    S.y ≪ₐ S.size V' i ∨ S.size V' i ≪ₐ S.y := by
  rw [Spot.size,← hx,← hy]
  cases ho : V'.order i with
  | none => exact .inr (no_cost _)
  | some k =>
    rw [AxisChoice.size_some]
    by_cases hk : k = 0
    · rw [hk,pow_zero]
      exact .inl (V.width_small hq.limit)
    rcases U.stable.split U.between (U.axes.low V' i k ho (Nat.pos_of_ne_zero hk)) with hu|hu
    · exact .inr (by simpa [Power.nat] using hu _ hq)
    exact .inl (by simpa [Power.nat] using hu _ hq)

end Tested
end Node
end Hierarchy.Family

end STLC3
