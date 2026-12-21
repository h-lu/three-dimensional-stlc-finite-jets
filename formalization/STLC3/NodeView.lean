/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SectorView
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

variable {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    (A : f.Scene b α μ R k) (hc : f.Common)

open MonotoneChart

def fastSet (F : Frame) (X : System m) (I : List (Label m)) : Set (FastLabel F X) :=
  {i | i.val ∈ I}

include A in
lemma fastSet_nonempty (hf : ∃ l ∈ I, X.vertex l 0 ≠ 0) : (fastSet F X I).Nonempty := by
  obtain ⟨j,hj,he⟩ := hf
  refine ⟨⟨j,fun hz => he ?_⟩,hj⟩
  have ht := F.point_coord (X.vertex j 0)
  rw [hz,A.orientation.fields A.rest] at ht
  exact ht.symm.trans (map_zero F.symm)

lemma choose_view (hl : l ≤ r) (hn : (fastSet F X I).Nonempty)
    (he : ∀ᶠ s in tiny, H.Good (h.track s l r)) :
    ∃ V : View H, ∀ᶠ s in tiny, V.Fits (fastSet F X I) (h.track s l r) := by
  refine pick_fixed ?_
  filter_upwards [he,f.dur_nonneg.filter_mono tiny_le,f.walk_cont.filter_mono tiny_le] with s hs ht hw
  exact View.exists_of hs (h.track_connected hw) (h.track_nonempty ht hl) hn

include A hc in
theorem sector (H : Fan F X) (hf : ∃ l ∈ I, X.vertex l 0 ≠ 0)
    (hb : (Nat.card (Fan.Tag F X)*4+1)*(M+1) ≤ B) :
    ∃ (V : View H) (l : ℕ), 0 < l ∧ l+M ≤ B ∧
      ∀ᶠ s in tiny, V.Fits (fastSet F X I) (h.track s l (l+M)) := by
  obtain ⟨l,hp,hr,he⟩ := h.uninterrupted A hc H hb
  obtain ⟨V,hV⟩ := h.choose_view (Nat.le_add_right ..) (fastSet_nonempty A hf) he
  exact ⟨V,l,hp,hr,hV⟩

end Node
end Hierarchy.Family
end STLC3
