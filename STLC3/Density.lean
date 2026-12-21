/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Clock
public import STLC3.Concatenation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion

variable {ι : Type*} [Fintype ι] {m : ℕ}

abbrev Coeff (ι : Type*) := ι → C(UnitTime,ℝ)

def atTime (a : Coeff ι) (i : ι) (s : ℝ) := a i (projIcc 0 1 zero_le_one s)
def density (a : Coeff ι) (s : ℝ) := ∑ i, atTime a i s
def duration (a : Coeff ι) := Clock.time (density a) 1

def blend (v : ι → Input m) (a : Coeff ι) (s : ℝ) : Input m :=
  fun j => (∑ i, atTime a i s * v i j) / density a s

variable {v : ι → Input m} {a : Coeff ι}

def Nonnegative (a : Coeff ι) := ∀ i t, 0 ≤ a i t

omit [Fintype ι] in
lemma continuous_coeff (a : Coeff ι) (i : ι) : Continuous (atTime a i) :=
  (a i).continuous.comp continuous_projIcc

lemma continuous_density (a : Coeff ι) : Continuous (density a) :=
  continuous_finsetSum _ fun i _ => continuous_coeff a i

lemma density_nonneg (ha : Nonnegative a) : 0 ≤ density a := fun _ =>
  Finset.sum_nonneg fun i _ => ha i _

lemma duration_nonneg (ha : Nonnegative a) : 0 ≤ duration a := by
  simpa [duration] using Clock.mono (continuous_density _) (density_nonneg ha) zero_le_one

lemma numerator (hv : ∀ i, InCube (v i)) (ha : Nonnegative a) (s : ℝ) (j : Fin m) :
    |∑ i, atTime a i s * v i j| ≤ density a s := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  have h₀ : 0 ≤ atTime a i s := ha i _
  rw [abs_mul,abs_of_nonneg h₀]
  exact mul_le_of_le_one_right h₀ (hv i j)

lemma blend_cube (hv : ∀ i, InCube (v i)) (ha : Nonnegative a) (s : ℝ) : InCube (blend v a s) := by
  intro j
  rw [blend,abs_div,abs_of_nonneg (density_nonneg ha s)]
  rcases (density_nonneg ha s).eq_or_lt with h|h
  · simp [show density a s = 0 from h.symm]
  exact (div_le_one h).mpr (numerator hv ha s j)

lemma blend_measurable (v : ι → Input m) (a : Coeff ι) : Measurable (blend v a) :=
  Measurable.of_eval fun _ =>
    (Finset.measurable_fun_sum _ fun i _ => (continuous_coeff a i).measurable.mul
      measurable_const).div (continuous_density a).measurable

lemma blend_eq (hv : ∀ i, InCube (v i)) (ha : Nonnegative a) (s : ℝ) (j : Fin m) :
    density a s * blend v a s j = ∑ i, atTime a i s * v i j := by
  by_cases h : density a s = 0
  · have hh := numerator hv ha s j
    rw [h] at hh
    rw [h,zero_mul,abs_nonpos_iff.mp hh]
  exact mul_div_cancel₀ _ h

lemma evaluate (hv : ∀ i, InCube (v i)) (ha : Nonnegative a) (s : ℝ) (p : FieldList m) :
    density a s • combine (blend v a s) p = ∑ i, atTime a i s • combine (v i) p := by
  simp only [combine,smul_add,Finset.smul_sum,smul_smul,blend_eq hv ha,Finset.sum_smul,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [density,Finset.sum_smul]

/-- The normalized convex control is sampled at a measurable inverse
of the cumulative duration. At a zero of the density both sides vanish. -/
theorem signal (hv : ∀ i, InCube (v i)) (ha : Nonnegative a) :
    ∃ w : Signal m, ∀ s ∈ UnitTime, ∀ p : FieldList m,
      density a s • combine (w (Clock.time (density a) s)) p =
        ∑ i, atTime a i s • combine (v i) p := by
  obtain ⟨g,hg,he⟩ := Clock.inverse (continuous_density a) (density_nonneg ha)
  refine ⟨⟨_,(blend_measurable v a).comp hg,fun t => blend_cube hv ha (g t)⟩,?_⟩
  intro s hs p
  rw [← evaluate hv ha]
  by_cases h : density a s = 0
  · simp [h]
  change density a s • combine (blend v a (g (Clock.time (density a) s))) p = _
  rw [he s hs h]

end Motion
end STLC3
