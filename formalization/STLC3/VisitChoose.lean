/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VisitSlot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K)

lemma dur_nonneg : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ f.dur s := by
  obtain ⟨_,_,hh⟩ := f.speed_bound
  exact hh.mono fun _ hs j => (hs j).1

namespace Visit

def spent (j : Fin n) (t : Times n) (r : ℝ) := Times.first j.val t + r • unit j

lemma spent_eq (j k : Fin n) (t : Times n) (r : ℝ) :
    spent j t r k = if k < j then t k else if k = j then r else 0 := by
  by_cases h : k = j
  · simp [spent,Times.first,unit_apply,h]
  simp [spent,Times.first,unit_apply,h]

lemma spent_valid {j : Fin n} {t : Times n} {r : ℝ} (ht : 0 ≤ t) (hr : r ∈ Icc 0 (t j)) :
    0 ≤ spent j t r ∧ spent j t r ≤ t ∧ Divided j (spent j t r) (t-spent j t r) := by
  refine ⟨fun k => ?_,fun k => ?_,fun k hk => ?_,fun k hk => ?_⟩
  · rw [spent_eq,Pi.zero_apply]
    split
    · exact ht _
    split
    · exact hr.1
    exact le_rfl
  · rw [spent_eq]
    split
    · exact le_rfl
    split
    · subst k; exact hr.2
    exact ht _
  · simp [spent_eq,hk.not_gt,hk.ne']
  simp [spent_eq,hk]

/-- The parameter and the spent time may both be ramified. -/
def choose (j : Fin n) {g u : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hz : g 0 = 0)
    (hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < g s) (hu : AnalyticAt ℝ u 0) (hu₀ : u 0 = 0)
    (ht : ∀ᶠ s in 𝓝[>] (0:ℝ), u s ∈ Icc 0 (f.dur (g s) j)) : f.Visit where
  base := g
  analytic := hg
  zero := hz
  pos := hp
  index := j
  pre s := spent j (f.dur (g s)) (u s)
  regular := ((first_analytic _ _).comp (f.dur_analytic.comp_of_eq hg hz)).fun_add
    (hu.fun_smul analyticAt_const)
  init := by simp [spent,hz,hu₀,f.dur_zero]
  chosen := by
    have hl : Tendsto g (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        simpa only [hz] using hg.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi 0)),hp⟩
    filter_upwards [ht,hl.eventually f.dur_nonneg] with s hs he
    exact spent_valid he hs

def after (j : Fin n) : f.Visit :=
  choose f j (g := fun s => s) (u := fun s => f.dur s j)
    analyticAt_id rfl self_mem_nhdsWithin (component f.dur_analytic j) (by simp [dur_zero])
    (f.dur_nonneg.mono fun _ hs => right_mem_Icc.mpr (hs j))

variable {f} {j k : Fin n}
lemma after_slot : (after f j).AtSlot j := (after f j).at_index

/-- A run of zero-duration slots between two active slots does not
affect the covector at their common endpoint. -/
lemma after_next (hjk : j < k) (he : ∀ l, j < l → l < k → ¬ f.Live l) :
    (after f j).AtSlot k := by
  have hd : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ l, j < l → l < k → f.dur s l = 0 := by
    refine eventually_all.mpr fun l => ?_
    by_cases h : j < l ∧ l < k
    · exact (f.dead_zero (he l h.1 h.2)).mono fun _ hs _ _ => hs
    exact Eventually.of_forall fun _ h₁ h₂ => (h ⟨h₁,h₂⟩).elim
  filter_upwards [hd] with s hs
  change Divided k (spent j (f.dur s) (f.dur s j)) (f.dur s - spent j (f.dur s) (f.dur s j))
  refine ⟨fun l hl => ?_,fun l hl => ?_⟩
  · have h := hjk.trans hl
    simp [spent_eq,h.not_gt,h.ne']
  rcases lt_trichotomy l j with h|rfl|h
  · simp [spent_eq,h]
  · simp [spent_eq]
  simp [spent_eq,h.not_gt,h.ne',hs l h hl]

end Visit
end Hierarchy.Family
end STLC3
