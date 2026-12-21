/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ViewTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Positions IntervalChain
variable {B D n m a : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {t : ℕ}

namespace Node
variable (h : f.Node a I)

open FastSector Tame.Preparation Scale
variable {s : ℝ} {p l r L M : ℕ} {H : Fan F X}

variable {V : View H} {u v w : ℝ → ℝ} {Q P : ℝ → State}
open RayHeight

open FastSector
variable {ν : Power} {σ : ℝ}

variable {C : Finset Power}

variable {h} {d e : Label m} {k : ℕ}


def Long (h : f.Node a I) (V : View H) (l r : ℕ) :=
  ∀ d ∈ I, ∀ Q, h.Inside l r Q → V.FitsLong d Q

def BetweenPowers (h : f.Node a I) (V : View H) (C : Finset Power) (l r : ℕ) :=
  ∀ ν ∈ C, ¬ h.Resonant V ν l r

lemma Matches.above (hm : Matches V ν Q) (ht : V.rad Q ≪ₐ 1) (hk : ν.n < k*ν.d) :
    (V.rad Q)^k ≪ₐ V.width Q := by
  have he := (less_power ht hk).trans hm.lower
  rw [pow_mul] at he
  exact he.root

lemma Matches.above_eq (hm : Matches V ν Q) (ht : V.rad Q ≪ₐ 1) (hk : ν.n ≤ k*ν.d) :
    (V.rad Q)^k ≲ₐ V.width Q := by
  rcases hk.eq_or_lt with he|he
  · have hl := hm.lower
    rw [he,pow_mul] at hl
    exact hl.root ν.pos
  exact (hm.above ht he).weak

lemma Matches.below (hm : Matches V ν Q) (ht : V.rad Q ≪ₐ 1) (hk : k*ν.d < ν.n) :
    V.width Q ≪ₐ (V.rad Q)^k := by
  have he := hm.upper.faint (less_power ht hk)
  rw [pow_mul] at he
  exact he.root

lemma Matches.carrier (hm : Matches V ν Q) (ht : V.rad Q ≪ₐ 1)
    (hh : ¬ V.FitsLong d Q) : V.Carrier d ν := by
  cases ho : V.order d with
  | none =>
    exfalso
    apply hh
    rw [View.FitsLong,V.size_inf ho,mul_zero]
    exact ⟨fun _ => no_cost _,fun _ => no_size _⟩
  | some k =>
    rw [View.FitsLong,V.size_fin ho,← pow_succ'] at hh
    by_cases hz : X.vertex d 0 = 0
    · exact ⟨k,ho,lt_of_not_ge fun he => hh ⟨fun h => (h hz).elim,
        fun _ => hm.above_eq ht he⟩,fun h => (h hz).elim⟩
    have he : (k+1)*ν.d ≤ ν.n := le_of_not_gt
      fun he => hh ⟨fun _ => hm.above ht he,fun h => (hz h).elim⟩
    exact ⟨k,ho,(Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) ν.pos).trans_le he,fun _ => he⟩

theorem Resonant.carrier (hh : h.Resonant V ν l r) (hl : ¬ h.Long V l r) :
    ∃ d ∈ I, V.Carrier d ν := by
  unfold Long at hl
  push Not at hl
  obtain ⟨d,hd,Q,hq,he⟩ := hl
  exact ⟨d,hd,(hh Q hq).carrier (V.rad_small hq.limit) he⟩

end Node
end Hierarchy.Family
end STLC3
