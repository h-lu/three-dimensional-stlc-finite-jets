/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SectorNearest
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


/-- The elapsed time just before group number t, including empty slots
in all descendants. Group indices start at zero. -/
def clock (_h : f.Node a I) (s : ℝ) (t : ℕ) :=
  tick (f.dur s) (edge f a (t*B))

def track (h : f.Node a I) (s : ℝ) (l r : ℕ) :=
  f.walk s '' Icc (h.clock s l) (h.clock s r)

lemma clock_le (ht : 0 ≤ f.dur s) : Monotone (h.clock s) :=
  fun _ _ he => tick_mono ht (edge_mono f a (Nat.mul_le_mul_right _ he))

lemma valid_time (ht : 0 ≤ f.dur s) (hr : r ≤ B) :
    h.clock s r ∈ Icc 0 (f.duration s) := by
  refine ⟨tick_nonneg ht _,?_⟩
  have hn := h.bound
  rw [h.depth,width_band,← edge_group] at hn
  rw [duration,← tick_last]
  exact tick_mono ht ((edge_mono f a (Nat.mul_le_mul_right _ hr)).trans hn)

lemma inhabited (g : Fin B) : Nonempty (Fin (h.count g)) := by
  have hi := h.size
  obtain ⟨x,_⟩ := h.occurs g (Nat.zero_lt_of_lt g.isLt) ⟨0,by omega⟩
  exact ⟨x⟩

lemma clock_lt (ht : 0 ≤ f.dur s) (hl : ∀ j, f.Live j ↔ 0 < f.dur s j)
    (hp : l < r) (hr : r ≤ B) : h.clock s l < h.clock s r := by
  let g : Fin B := ⟨l,hp.trans_le hr⟩
  obtain ⟨x⟩ := h.inhabited g
  let j := h.index g x
  have hh := h.cell g x
  have hi : tick (f.dur s) j.val < tick (f.dur s) (j.val+1) := by
    rw [tick_next]
    exact lt_add_of_pos_right _ ((hl _).mp (h.valid g x).2)
  exact lt_of_le_of_lt (tick_mono ht hh.1) (hi.trans_le (tick_mono ht
    ((show j.val+1 ≤ _ from hh.2).trans (edge_mono f a (Nat.mul_le_mul_right _ hp)))))

lemma time_subset (ht : 0 ≤ f.dur s) (hr : r ≤ B) :
    Icc (h.clock s l) (h.clock s r) ⊆ Icc 0 (f.duration s) :=
  Icc_subset_Icc (tick_nonneg ht _) (h.valid_time ht hr).2

lemma track_nonempty (ht : 0 ≤ f.dur s) (hl : l ≤ r) : (h.track s l r).Nonempty :=
  (nonempty_Icc.mpr (h.clock_le ht hl)).image (f.walk s)

lemma track_connected (hc : Continuous (f.walk s)) : IsPreconnected (h.track s l r) :=
  isPreconnected_Icc.image _ hc.continuousOn

end Node
end Hierarchy.Family
end STLC3
