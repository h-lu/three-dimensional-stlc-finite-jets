/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaleCuts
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


structure Window (h : f.Node a I) (V : View H) (l r : ℕ) : Prop where
  pos : 0 < l
  order : l ≤ r
  bound : r ≤ B
  fits : ∀ᶠ s in tiny, V.Fits (fastSet F X I) (h.track s l r)

def AtTime (h : f.Node a I) (l r : ℕ) (u : ℝ → ℝ) :=
  ∀ᶠ s in tiny, u s ∈ Icc (h.clock s l) (h.clock s r)

def Inside (h : f.Node a I) (l r : ℕ) (Q : ℝ → State) :=
  ∀ᶠ s in tiny, Q s ∈ h.track s l r

def markTime (h : f.Node a I) (l : ℕ) := fun s => h.clock s l

def pointTime (f : Family B D F i X univ K) (u : ℝ → ℝ) := fun s => f.walk s (u s)

lemma AtTime.inside {h : f.Node a I} (hu : h.AtTime l r u) :
    h.Inside l r (pointTime f u) :=
  hu.mono fun _ hs => mem_image_of_mem _ hs

lemma Inside.lift {h : f.Node a I} (hq : h.Inside l r Q) :
    ∃ u, h.AtTime l r u ∧ ∀ᶠ s in tiny, pointTime f u s = Q s := by
  obtain ⟨u,hu⟩ := select_eventually (P := fun s x =>
    x ∈ Icc (h.clock s l) (h.clock s r) ∧ f.walk s x = Q s) hq
  exact ⟨u,hu.mono fun _ h => h.1,hu.mono fun _ h => h.2⟩

lemma Inside.limit {h : f.Node a I} (hq : h.Inside l r Q) :
    Tendsto Q (tiny : Filter ℝ) (𝓝 0) := by
  refine tendsto_def.mpr fun S hS => ?_
  filter_upwards [hq,(f.walk_small (eventually_mem_set.mpr hS)).filter_mono tiny_le]
    with s hs ht
  obtain ⟨x,_,he⟩ := hs
  rw [mem_preimage,← he]
  exact ht x

namespace Window
variable {h} (W : h.Window V l r)
include W

omit W in
lemma at_time (hl : l ≤ p) (hr : p ≤ r) : h.AtTime l r (h.markTime p) := by
  filter_upwards [f.dur_nonneg.filter_mono tiny_le] with s hs
  exact ⟨h.clock_le hs hl,h.clock_le hs hr⟩

lemma time (hu : h.AtTime l r u) : ∀ᶠ s in tiny, u s ∈ Ioc 0 (f.duration s) := by
  filter_upwards [hu,f.dur_nonneg.filter_mono tiny_le,f.live_iff.filter_mono tiny_le] with s hs ht he
  exact h.track_positive ht he W.pos W.order W.bound hs

lemma positive (hq : h.Inside l r Q) : ∀ᶠ s in tiny, 0 < V.x (Q s) ∧ 0 < V.y (Q s) :=
  (W.fits.and hq).mono fun _ h => h.1.pos _ h.2

lemma before : h.AtTime l r (h.markTime l) := at_time le_rfl W.order

lemma after : h.AtTime l r (h.markTime r) := at_time W.order le_rfl

lemma restrict (hl : l ≤ p) (hp : p ≤ M) (hr : M ≤ r) : h.Window V p M := by
  refine ⟨W.pos.trans_le hl,hp,hr.trans W.bound,?_⟩
  filter_upwards [W.fits,f.dur_nonneg.filter_mono tiny_le] with s hs ht
  have hm : h.track s p M ⊆ h.track s l r :=
    image_mono (Icc_subset_Icc (h.clock_le ht hl) (h.clock_le ht hr))
  exact ⟨fun _ hx => hs.region _ (hm hx),
    ⟨hs.nearest.1,fun b hb _ hx => hs.nearest.2 b hb _ (hm hx)⟩,fun _ hx => hs.pos _ (hm hx)⟩

end Window
end Node
end Hierarchy.Family
end STLC3
