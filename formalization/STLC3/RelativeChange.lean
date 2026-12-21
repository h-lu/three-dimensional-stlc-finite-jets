/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FactorExtend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α : Type} {ι : Type} {u : Ultrafilter α} {b : ι → α → ℝ} {r a t : ℝ}

/-- Relative perturbations preserve zero exactly. -/
def Close (r a t : ℝ) := ∃ w : ℝ, |w| < r ∧ t = a*(1+w)

lemma Close.refl (hr : 0 < r) (a : ℝ) : Close r a a :=
  ⟨0,by simpa,by simp⟩

lemma Close.mono {s : ℝ} (h : Close r a t) (hs : r ≤ s) : Close s a t := by
  obtain ⟨w,hw,he⟩ := h
  exact ⟨w,hw.trans_le hs,he⟩

lemma Close.zero (h : Close r 0 t) : t = 0 := by
  obtain ⟨_,_,he⟩ := h
  rwa [zero_mul] at he

lemma Close.change (h : Close r a t) : |(t-a)/a| < r ∧ t = a*(1+(t-a)/a) := by
  obtain ⟨w,hw,rfl⟩ := h
  by_cases h : a = 0
  · simpa [h] using (abs_nonneg _).trans_lt hw
  have he : (a*(1+w)-a)/a = w := by field_simp; ring
  rw [he]
  exact ⟨hw,rfl⟩

/-- The first point is generic for u. At the second point, the
relative changes of all selected quantities tend to zero. -/
def changes (u : Ultrafilter α) (b : ι → α → ℝ) : Filter (α × α) where
  sets := {S | ∃ (s : Finset ι) (r : ℝ), 0 < r ∧
    ∀ᶠ x in u, ∀ y, (∀ i ∈ s, Close r (b i x) (b i y)) → (x,y) ∈ S}
  univ_sets := ⟨∅,1,one_pos,Eventually.of_forall fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro S T ⟨s,r,hr,h⟩ hST
    exact ⟨s,r,hr,h.mono fun _ hx y hy => hST (hx y hy)⟩
  inter_sets := by
    classical
    rintro S T ⟨s,r,hr,h⟩ ⟨t,a,ha,g⟩
    refine ⟨s ∪ t,min r a,lt_min hr ha,?_⟩
    filter_upwards [h,g] with x hx gx y hy
    exact ⟨hx y (fun i hi => (hy i (Finset.mem_union_left _ hi)).mono (min_le_left _ _)),
      gx y (fun i hi => (hy i (Finset.mem_union_right _ hi)).mono (min_le_right _ _))⟩

lemma diagonal (u : Ultrafilter α) (b : ι → α → ℝ) :
    Tendsto (fun x => (x,x)) (u : Filter α) (changes u b) := by
  rintro S ⟨s,r,hr,h⟩
  exact h.mono fun x hx => hx x fun _ _ => Close.refl hr _

instance proper (u : Ultrafilter α) (b : ι → α → ℝ) : NeBot (changes u b) :=
  (diagonal u b).neBot

lemma first (u : Ultrafilter α) (b : ι → α → ℝ) :
    Tendsto Prod.fst (changes u b) (u : Filter α) :=
  fun _ h => ⟨∅,1,one_pos,(eventually_mem_set.mpr h).mono fun _ hx _ _ => hx⟩

def center (u : Ultrafilter α) (b : ι → α → ℝ) : Base (changes u b) :=
  (Base.total u).pull (first u b)

def delta (b : ι → α → ℝ) (i : ι) (p : α × α) := (b i p.2-b i p.1)/b i p.1

lemma close_at (u : Ultrafilter α) (b : ι → α → ℝ) (hr : 0 < r) (i : ι) :
    ∀ᶠ p in changes u b, Close r (b i p.1) (b i p.2) :=
  ⟨{i},r,hr,Eventually.of_forall fun _ _ h => h _ (Finset.mem_singleton_self _)⟩

lemma small_delta (u : Ultrafilter α) (b : ι → α → ℝ) (i : ι) :
    Tendsto (delta b i) (changes u b) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro r hr
  filter_upwards [close_at u b hr i] with p hp
  rw [Real.dist_eq,sub_zero]
  exact hp.change.1

lemma factored_at (u : Ultrafilter α) (b : ι → α → ℝ) (i : ι) :
    Factored (center u b) (delta b) (fun p => b i p.2) := by
  have hz := small_delta u b
  refine ⟨fun p => b i p.1,_,(Base.total u).pull_known (first u b) (a := b i) trivial,
    (FiniteForm.const _ hz 1).add (FiniteForm.coord _ hz i),?_,?_⟩
  · simpa using! (hz i).const_add 1
  exact (close_at u b one_pos i).mono fun _ h => h.change.2

end Tame.Preparation
end STLC3
