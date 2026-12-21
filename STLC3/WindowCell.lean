/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CommonPowers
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

def InWindow (_h : f.Node a I) (l r : ℕ) (j : Fin n) :=
  j.val ∈ Ico (edge f a (l*B)) (edge f a (r*B))

lemma edge_bound (h : f.Node a I) (hr : r ≤ B) : edge f a (r*B) ≤ n := by
  apply (edge_mono f a (Nat.mul_le_mul_right B hr)).trans
  have he := h.bound
  rwa [h.depth,width_band,← edge_group] at he

lemma InWindow.mem (hj : h.InWindow l r j) (hr : r ≤ B) : i j ∈ I := by
  apply h.entry ((Nat.le_add_right _ _).trans hj.1)
  rw [h.depth,width_band,← edge_group]
  exact hj.2.trans_le (edge_mono f a (Nat.mul_le_mul_right _ hr))

lemma InWindow.index (x : Fin (h.count g)) (hl : l ≤ g.val) (hr : g.val < r) :
    h.InWindow l r (h.index g x) :=
  ⟨(edge_mono f a (Nat.mul_le_mul_right _ hl)).trans (h.cell g x).1,
    (h.cell g x).2.trans_le (edge_mono f a (Nat.mul_le_mul_right _ hr))⟩

lemma InWindow.time (hj : h.InWindow l r j) (ht : 0 ≤ f.dur s)
    {x : ℝ} (hx : x ∈ Icc 0 (f.dur s j)) :
    tick (f.dur s) j.val + x ∈ Icc (h.clock s l) (h.clock s r) := by
  refine ⟨(tick_mono ht hj.1).trans (le_add_of_nonneg_right hx.1),?_⟩
  refine (add_le_add_right hx.2 _).trans ?_
  rw [← tick_next]
  exact tick_mono ht hj.2

lemma InWindow.inside (hj : h.InWindow l r j) (hu : f.OnSlot j u) :
    h.Inside l r (f.sampleAt j u) := by
  filter_upwards [f.dur_nonneg.filter_mono tiny_le,hu] with s ht hs
  exact ⟨_,hj.time ht hs,f.walk_at ht hs⟩

lemma Inside.congr (hq : h.Inside l r Q) (he : Q =ᶠ[tiny] P) : h.Inside l r P :=
  (hq.and he).mono fun _ hh => hh.2 ▸ hh.1

def boundaryTime (f : Family B D F i X univ K) (t : ℕ) :=
  fun s => tick (f.dur s) t

lemma at_boundary (hl : edge f a (l*B) ≤ t) (hr : t ≤ edge f a (r*B)) :
    h.AtTime l r (boundaryTime f t) := by
  filter_upwards [f.dur_nonneg.filter_mono tiny_le] with s ht
  exact ⟨tick_mono ht hl,tick_mono ht hr⟩

lemma edge_sample (f : Family B D F i X univ K) (j : Fin n) :
    pointTime f (boundaryTime f j.val) =ᶠ[tiny] f.sampleAt j 0 := by
  filter_upwards [f.dur_nonneg.filter_mono tiny_le] with s ht
  simpa only [add_zero] using! walk_at (f := f) ht (j := j) (left_mem_Icc.mpr (ht j))

end Node
end Hierarchy.Family
end STLC3
