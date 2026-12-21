/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.IntegralDriver
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Clock

variable {ρ f : ℝ → ℝ} {x y : ℝ}

/-- A nonconstant clock has a unique preimage at any point
where its density is nonzero, including endpoints. -/
lemma unique (hm : Monotone f) (hd : HasDerivAt f (ρ x) x)
    (h : ρ x ≠ 0) (he : f y = f x) : y = x := by
  by_contra hn
  apply h
  have hx : x ∈ Icc (min x y) (max x y) := ⟨min_le_left _ _,le_max_left _ _⟩
  have hu := uniqueDiffOn_Icc (min_lt_max.mpr (Ne.symm hn)) x hx
  have hh : HasDerivWithinAt f 0 (Icc (min x y) (max x y)) x := by
    refine (hasDerivWithinAt_const x _ (f x)).congr ?_ rfl
    intro t ht
    rcases lt_or_gt_of_ne hn with h|h
    · rw [min_eq_right h.le,max_eq_left h.le] at ht
      exact (hm.eq_of_ge_of_le he ht.1 ht.2).trans he
    rw [min_eq_left h.le,max_eq_right h.le] at ht
    exact hm.eq_of_ge_of_le he.symm ht.1 ht.2
  exact (hd.hasDerivWithinAt.derivWithin hu).symm.trans (hh.derivWithin hu)

lemma right_inverse (hm : Monotone f) (hc : Continuous f) :
    ∃ g : ℝ → ℝ, Monotone g ∧ ∀ t ∈ Icc (0:ℝ) 1, f (g (f t)) = f t := by
  let I := Icc (f 0) (f 1)
  have h (z : I) : ∃ t ∈ Icc (0:ℝ) 1, f t = z.val :=
    intermediate_value_Icc zero_le_one hc.continuousOn z.property
  choose k _ hk using h
  have h₁ : Monotone k := by
    intro a b hab
    rcases hab.eq_or_lt with h|h
    · exact le_of_eq (congrArg k h)
    by_contra! hh
    have h₂ := hm hh.le
    rw [hk,hk] at h₂
    exact h.not_ge h₂
  let π := projIcc _ _ (hm zero_le_one)
  refine ⟨k ∘ π,h₁.comp (monotone_projIcc _),fun t ht => ?_⟩
  have h₂ : f t ∈ I := ⟨hm ht.1,hm ht.2⟩
  rw [Function.comp_apply,hk,show π (f t) = ⟨f t,h₂⟩ from projIcc_of_mem _ h₂]

def time (ρ : ℝ → ℝ) (s : ℝ) := ∫ r in (0:ℝ)..s, ρ r

@[simp] lemma time_zero : time ρ 0 = 0 := intervalIntegral.integral_same

lemma derivative (h : Continuous ρ) (s : ℝ) : HasDerivAt (time ρ) (ρ s) s :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

lemma mono (h : Continuous ρ) (h₀ : 0 ≤ ρ) : Monotone (time ρ) :=
  monotone_of_hasDerivAt_nonneg (derivative h) h₀

theorem inverse (h : Continuous ρ) (h₀ : 0 ≤ ρ) :
    ∃ g : ℝ → ℝ, Measurable g ∧
      ∀ t ∈ Icc (0:ℝ) 1, ρ t ≠ 0 → g (time ρ t) = t := by
  have hm := mono h h₀
  obtain ⟨g,hg,he⟩ := right_inverse hm (continuous_iff_continuousAt.mpr
    (fun t => (derivative h t).continuousAt))
  exact ⟨g,hg.measurable,fun t ht hd => unique hm (derivative h t) hd (he t ht)⟩

theorem change {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Continuous ρ) (h₀ : 0 ≤ ρ) (g : ℝ → E) (t : ℝ) :
    (∫ r in (0:ℝ)..t, ρ r • g (time ρ r)) = ∫ r in (0:ℝ)..time ρ t, g r := by
  have hc : Continuous (time ρ) :=
    continuous_iff_continuousAt.mpr fun x => (derivative h x).continuousAt
  simpa only [time_zero,Function.comp_apply] using
    intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (a := 0) (b := t)
      (g := g) hc.continuousOn (fun x _ => derivative h x) (fun x _ => h₀ x)

end Clock
end STLC3
