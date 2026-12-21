/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowCell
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


variable {h}

variable {S : (ℝ → State) → Prop}

lemma cell_time (ht : ∀ᶠ s in tiny, u s ∈ Icc (boundaryTime f j.val s)
    (boundaryTime f (j.val+1) s)) :
    ∃ v, f.OnSlot j v ∧ f.sampleAt j v =ᶠ[tiny] pointTime f u := by
  let v := fun s => u s - boundaryTime f j.val s
  have hv : f.OnSlot j v := by
    filter_upwards [ht] with s hs
    obtain ⟨ha,hb⟩ := hs
    rw [boundaryTime,tick_next] at hb
    exact ⟨sub_nonneg.mpr ha,sub_le_iff_le_add'.mpr hb⟩
  refine ⟨v,hv,?_⟩
  filter_upwards [hv,f.dur_nonneg.filter_mono tiny_le] with s hs he
  have hh := f.walk_at he hs
  unfold v boundaryTime at hh
  rw [add_sub_cancel] at hh
  exact hh.symm

/-- Propagate a statement through all active slots and every intermediate
point of a closed time window. A slot of zero duration contributes no step. -/
lemma propagate (hl : l ≤ r) (hr : r ≤ B)
    (hS : S (pointTime f (h.markTime l)))
    (congr : ∀ {P Q}, P =ᶠ[tiny] Q → S P → S Q)
    (step : ∀ (j : Fin n), h.InWindow l r j → f.Live j →
      ∀ u, f.OnSlot j u → S (f.sampleAt j 0) → S (f.sampleAt j u))
    (hq : h.Inside l r Q) : S Q := by
  have main (k : ℕ) (hk : edge f a (l*B) ≤ k) (he : k ≤ edge f a (r*B))
      (u : ℝ → ℝ) (hu : ∀ᶠ s in tiny, u s ∈ Icc (h.markTime l s) (boundaryTime f k s)) :
      S (pointTime f u) := by
    induction k,hk using Nat.le_induction generalizing u with
    | base =>
      refine congr ?_ hS
      filter_upwards [hu] with s hs
      exact congrArg (f.walk s) (le_antisymm hs.1 hs.2)
    | succ k hk ih =>
      by_cases hb : ∀ᶠ s in tiny, u s ≤ boundaryTime f k s
      · exact ih (Nat.le_of_succ_le he) u ((hu.and hb).mono fun _ h => ⟨h.1.1,h.2⟩)
      let j : Fin n := ⟨k,he.trans (h.edge_bound hr)⟩
      have hh : ∀ᶠ s in tiny, boundaryTime f k s < u s :=
        (Ultrafilter.eventually_not.mpr hb).mono fun _ h => lt_of_not_ge h
      have hj : f.Live j := by
        obtain ⟨s,hs,hm,ht⟩ := (hu.and (hh.and (f.live_iff.filter_mono tiny_le))).exists
        have hn : boundaryTime f k s < boundaryTime f (j.val+1) s := hm.trans_le hs.2
        rw [boundaryTime,boundaryTime,tick_next] at hn
        exact (ht j).mpr ((lt_add_iff_pos_right _).mp hn)
      have hk' : S (pointTime f (boundaryTime f k)) := by
        apply ih (Nat.le_of_succ_le he)
        filter_upwards [f.dur_nonneg.filter_mono tiny_le] with s hs
        exact ⟨tick_mono hs hk,le_rfl⟩
      obtain ⟨v,hv,hv'⟩ := cell_time (f := f) (j := j) (u := u)
        ((hu.and hh).mono fun _ h => ⟨h.2.le,h.1.2⟩)
      exact congr hv' (step j ⟨hk,he⟩ hj v hv (congr (edge_sample f j) hk'))
  obtain ⟨u,hu,he⟩ := hq.lift
  exact congr he (main _ (edge_mono f a (Nat.mul_le_mul_right _ hl)) le_rfl u hu)

end Node
end Hierarchy.Family
end STLC3
