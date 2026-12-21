/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NodeClock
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


lemma window (ht : 0 ≤ f.dur s) (hl : ∀ j, f.Live j ↔ 0 < f.dur s j)
    (Z : Finset ℝ) (hz : Z.card ≤ L) (hb : (L+1)*(M+1) ≤ B) :
    ∃ l, 0 < l ∧ l+M ≤ B ∧ ∀ x ∈ Icc (h.clock s l) (h.clock s (l+M)), x ∉ Z := by
  let k (i : Fin (L+1)) := i.val*(M+1)+1
  have he (i : Fin (L+1)) : k i + M = (i.val+1)*(M+1) := by
    rw [Nat.succ_mul]
    unfold k
    omega
  have hr (i : Fin (L+1)) : k i + M ≤ B := by
    rw [he]
    exact (Nat.mul_le_mul_right _ i.isLt).trans hb
  by_contra! ho
  choose x hx hx' using fun i => ho (k i) (Nat.succ_pos _) (hr i)
  let y (i : Fin (L+1)) : ↥Z := ⟨x i,hx' i⟩
  have hy : StrictMono y := by
    intro i j hij
    have hp : k i + M < k j := by
      rw [he]
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_right (M+1) hij)
    exact ((hx i).2.trans_lt (h.clock_lt ht hl hp (le_trans (Nat.le_add_right _ _) (hr j)))).trans_le
      (hx j).1
  have hn := Fintype.card_le_of_injective _ hy.injective
  rw [Fintype.card_fin,Fintype.card_coe] at hn
  omega

lemma track_positive (ht : 0 ≤ f.dur s) (hl : ∀ j, f.Live j ↔ 0 < f.dur s j)
    (hp : 0 < l) (he : l ≤ r) (hr : r ≤ B) :
    Icc (h.clock s l) (h.clock s r) ⊆ Ioc 0 (f.duration s) := fun _ hx =>
  ⟨((tick_nonneg ht _).trans_lt (h.clock_lt ht hl hp (he.trans hr))).trans_le hx.1,
    hx.2.trans (h.valid_time ht hr).2⟩

lemma pick_fixed {ι : Type} [Finite ι] {P : ℝ → ι → Prop}
    (h : ∀ᶠ s in tiny, ∃ i, P s i) : ∃ i, ∀ᶠ s in tiny, P s i := by
  obtain ⟨i,hi⟩ := frequently_exists.mp h.frequently
  exact ⟨i,Ultrafilter.frequently_iff_eventually.mp hi⟩

end Node
end Hierarchy.Family
end STLC3
