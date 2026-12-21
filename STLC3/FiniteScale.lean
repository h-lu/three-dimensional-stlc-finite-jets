/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UltraBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Scale
variable {α ι : Type} {U : Ultrafilter α} {x : ι → α → ℝ} {y : α → ℝ}


lemma lost {z r : Value U} (h : ¬(0 < z ∧ r ≪ₐ z)) :
    max z 0 ≲ₐ r := by
  rcases le_or_gt z 0 with hz|hz
  · rw [max_eq_right hz]; exact no_size _
  rw [max_eq_left hz.le]
  by_contra hr
  exact h ⟨hz,smaller hr⟩

lemma expensive {z r : Value U} (h : ¬max z 0 ≲ₐ r) :
    0 < z ∧ r ≪ₐ z := not_not.mp (fun hh => h (lost hh))

lemma smaller_than {z : α → ℝ} (h : ¬max (-(along U z)) 0 ≲ₐ along U y) (C : ℝ) :
    ∀ᶠ a in U, z a < -(C*y a) := by
  obtain ⟨hz,he⟩ := expensive h
  have hb := ((scalar_size U C).bounded _).faint he
  have hd := (le_abs_self _).trans_lt (hb.lt hz)
  rw [← along_const,← along_mul,← along_neg,along_lt] at hd
  exact hd.mono fun _ ha => by linarith

variable [Fintype ι]

lemma list_upper (hy : 0 < along U y) (h : ∀ i, max (along U (x i)) 0 ≲ₐ along U y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in U, ∀ i, x i a ≤ C * y a := by
  have hm (i : ι) : ∃ n : ℕ, ∀ᶠ a in U, x i a ≤ n * y a := by
    obtain ⟨n,hn⟩ := h i
    rw [abs_of_pos hy,abs_of_nonneg (le_max_right _ _)] at hn
    have hh := (le_max_left _ _).trans hn
    rw [← along_nat,← along_mul,along_le] at hh
    exact ⟨n,hh⟩
  choose n hn using hm
  refine ⟨∑ i, (n i:ℝ),by positivity,?_⟩
  filter_upwards [along_pos.mp hy,eventually_all.mpr hn] with a ha he i
  exact (he i).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun j => (n j : ℝ)) (fun _ _ => by positivity)
      (Finset.mem_univ i)) ha.le)

lemma list_lower (h : ∀ i, 1 ≲ₐ along U (x i)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ a in U, ∀ i, c ≤ |x i a| := by
  have hm (i : ι) : ∃ n : ℕ, ∀ᶠ a in U, 1 ≤ (n:ℝ) * |x i a| := by
    obtain ⟨n,hn⟩ := h i
    rw [abs_one,← along_abs,← along_nat,← along_mul,← along_one U,along_le] at hn
    exact ⟨n,hn⟩
  choose n hn using hm
  let C := ∑ i, (n i:ℝ)
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨1/(C+1),by positivity,?_⟩
  filter_upwards [eventually_all.mpr hn] with a he i
  rw [div_le_iff₀ (by positivity : 0 < C+1),mul_comm]
  have hl : (n i:ℝ) ≤ C := Finset.single_le_sum (f := fun j => (n j:ℝ))
    (fun _ _ => by positivity) (Finset.mem_univ i)
  exact (he i).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

end Scale
end STLC3
