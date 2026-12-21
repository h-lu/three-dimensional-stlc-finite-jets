/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DirectionDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z e : E} {r t δ ε η ρ κ : ℝ}

variable {ι : Type} [LinearOrder ι] {s : Set ι} {u v a b : ι}
    {Q : ι → ℝ} {Y : ι → E} {n : ℕ}

variable {T : ι → ℝ} {M N R B : ℝ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {W : ι → H} {P : H →L[ℝ] E}

/-- Consequences of a single differential link for two consecutive
prefix vectors. The map P shifts the last coordinate into the preceding
slot, and T integrates the speed times the larger prefix norm. -/
structure Step (Y : ι → E) (W : ι → H) (P : H →L[ℝ] E) (Q T : ι → ℝ)
    (s : Set ι) (ρ : ℝ) : Prop where
  bounded : ∃ N : ℝ, ∀ x ∈ s, ‖Y x‖ ≤ N
  proj : ∀ w, ‖P w‖ ≤ ‖w‖
  cover : ∀ x ∈ s, ‖W x‖ ≤ ‖Y x‖ + ‖P (W x)‖
  mono : MonotoneOn T s
  integral : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → ∀ (M : ℝ), (∀ z ∈ Icc x y, ‖Y z‖ ≤ M) →
    ∀ (e : E) (η : ℝ), 0 ≤ η →
    (∀ z ∈ Icc x y, ‖P (W z) - ‖W z‖ • e‖ ≤ η * ‖W z‖ + 2*(M+Q y)) →
    ‖Y y - Y x - (T y - T x) • e‖ ≤ ρ*(M+Q y)+η*(T y-T x)

omit [InnerProductSpace ℝ H] in
lemma invisible {w : H} (h : ¬ (w ≠ 0 ∧ B ≤ ‖w‖)) (hb : 0 ≤ B) :
    ‖w‖ ≤ B := by
  by_cases he : w = 0
  · simpa [he]
  exact (lt_of_not_ge (fun hx => h ⟨he,hx⟩)).le

lemma Step.approx {w : ι} (h : Step Y W P Q T s ρ)
    (ha : Visible W Q 1 a) (hh : a ∈ Icc u v)
    (hc : Close W Q η 1 u v) (hη : 0 ≤ η)
    (h₀ : ∀ x ∈ s, 0 ≤ Q x) (hq : MonotoneOn Q s) (hs : Icc u v ⊆ s)
    (hx : b ∈ Icc u v) (hz : w ∈ Icc u v) (hw : w ≤ b) (hm : 0 ≤ M) :
    ‖P (W w) - ‖W w‖ • P (unit (W a))‖ ≤ η * ‖W w‖ + 2*(M+Q b) := by
  by_cases he : Visible W Q 1 w
  · have hd := hc.distance hh hz ha he
    have hg : P (W w) - ‖W w‖ • P (unit (W a)) =
        ‖W w‖ • P (unit (W w)-unit (W a)) := by
      have h₁ := congrArg P (unscale (W w))
      rw [map_smul] at h₁
      rw [map_sub,smul_sub,h₁]
    rw [hg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),mul_comm η]
    have hn := h₀ b (hs hx)
    exact (mul_le_mul_of_nonneg_left ((h.proj _).trans hd.le) (norm_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))
  have he' := invisible (w := W w) he (by simpa using h₀ _ (hs hz))
  rw [one_mul] at he'
  have ht := he'.trans (hq (hs hz) (hs hx) hw)
  have hl := h.proj (unit (W a))
  rw [unit_norm ha.1] at hl
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  linarith [h.proj (W w),mul_le_of_le_one_right (norm_nonneg (W w)) hl,
    mul_nonneg hη (norm_nonneg (W w))]

end IntervalChain
end STLC3
