/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaledJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Visit Tame.Preparation
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c : ℝ}
    {α : Type} {u : Ultrafilter α} {s : α → ℝ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] 
    {f : Family B D F i X univ K} {j k l : Fin n}

def intervening (f : Family B D F i X univ K) (t : ℝ) (j k : Fin n) :=
  ∑ l, if j < l then f.speed t l * (if l < k then f.skew t l k else 0) else 0

lemma extended_between (f : Family B D F i X univ K) (t : ℝ)
    (h : f.moving.Regular i X (f.center t)) (j k : Fin n) :
    (f.extended t h).between j k = f.intervening t j k := by
  simp only [Data.between,intervening,f.terminal_cross]
  rfl

namespace ScaledPair
variable (A : ScaledPair f u s j k E)

lemma speed_small (hl : l ∈ Ioo j k) :
    Tendsto (fun a => f.speed (s a) l / A.d l a) (u : Filter α) (𝓝 0) := by
  obtain ⟨K,hK,hh⟩ := f.speed_bound
  have ht := (A.short l hl).const_mul K
  rw [mul_zero] at ht
  have he := A.pos l (Ioo_subset_Icc_self hl)
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [A.base.eventually hh,he] with a ha hp
    exact div_nonneg (ha l).2.2.1 hp.le
  filter_upwards [A.base.eventually hh,he] with a ha hp
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (ha l).2.2.2 hp.le

variable [CompleteSpace E] {M : α → ℝ} {p : E →L[ℝ] ℝ}

/-- A short intermediate segment contributes a vanishing term, even when
its original field has a different time scale from either chosen field. -/
lemma short_skew (hp : Tendsto (A.dual M) (u : Filter α) (𝓝 p)) (hl : l ∈ Ioo j k) :
    Tendsto (fun a => A.d k a * (f.speed (s a) l * f.skew (s a) l k) / M a)
      (u : Filter α) (𝓝 0) := by
  have ht := (A.speed_small hl).mul (A.skew_limit hp (Ioo_subset_Icc_self hl))
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards [A.pos l (Ioo_subset_Icc_self hl)] with a ha
  rw [← mul_div_assoc]
  congr 1
  field_simp

theorem between_limit (hp : Tendsto (A.dual M) (u : Filter α) (𝓝 p)) :
    Tendsto (fun a => A.d k a * f.intervening (s a) j k / M a)
      (u : Filter α) (𝓝 0) := by
  simp only [intervening,Finset.mul_sum,Finset.sum_div]
  rw [← Finset.sum_const_zero (s := Finset.univ (α := Fin n)) (M := ℝ)]
  refine tendsto_finsetSum _ fun l _ => ?_
  by_cases h₁ : j < l
  · by_cases h₂ : l < k
    · simpa only [ite_eq_left h₁,ite_eq_left h₂] using A.short_skew hp ⟨h₁,h₂⟩
    simp [h₂]
  simp [h₁]

end ScaledPair
end Hierarchy.Family
end STLC3
