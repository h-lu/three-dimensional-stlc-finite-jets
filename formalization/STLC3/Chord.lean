/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AbsoluteChain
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

def unit (x : E) := ‖x‖⁻¹ • x

def point (e x : E) := inner ℝ e (unit x)

lemma unit_norm (hx : x ≠ 0) : ‖unit x‖ = 1 := by
  rw [unit,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

lemma unscale (x : E) : ‖x‖ • unit x = x := by
  by_cases hx : x = 0
  · simp [hx]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _

lemma point_le (he : ‖e‖ ≤ 1) (hx : x ≠ 0) : |point e x| ≤ 1 := by
  apply (abs_real_inner_le_norm e (unit x)).trans
  rwa [unit_norm hx,mul_one]

lemma point_gap (he : ‖e‖ ≤ 1) (x y : E) :
    |point e y - point e x| ≤ ‖unit y - unit x‖ := by
  rw [point,point,← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) he)

lemma unit_pair (x y : E) : inner ℝ x (unit y) = ‖x‖ * inner ℝ (unit x) (unit y) := by
  rw [← real_inner_smul_left,unscale]

lemma pair_self (hx : x ≠ 0) : inner ℝ x (unit x) = ‖x‖ := by
  rw [unit_pair,real_inner_self_eq_norm_sq,unit_norm hx,one_pow,mul_one]

lemma chord (hx : x ≠ 0) (hy : y ≠ 0) :
    2 * inner ℝ (y - x) (unit y - unit x) =
      (‖x‖+‖y‖) * ‖unit y - unit x‖^2 := by
  rw [inner_sub_left,inner_sub_right,inner_sub_right,pair_self hx,pair_self hy,
    unit_pair,unit_pair x,real_inner_comm (unit y) (unit x),
    norm_sub_sq_real,unit_norm hx,unit_norm hy]
  ring

/-- Directed increments with a relative error at the two ends. -/
def Forward (e : E) (η : ℝ) (x y : E) :=
  ∃ r : ℝ, 0 ≤ r ∧ r ≤ 4*(‖x‖+‖y‖) ∧
    ‖y-x-r • e‖ ≤ η * (‖x‖+‖y‖)

lemma Forward.rise (hf : Forward e η x y) (hx : x ≠ 0) (hy : y ≠ 0)
    (hd : 0 < δ) (hη : η ≤ δ^2/8) (hδ : δ ≤ ‖unit y-unit x‖) :
    δ^2/16 ≤ point e y - point e x := by
  obtain ⟨r,hr,hr',he⟩ := hf
  have hn : 0 < ‖x‖+‖y‖ := add_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
  have h₂ : ‖unit y-unit x‖ ≤ 2 := by
    simpa [unit_norm hx,unit_norm hy,one_add_one_eq_two] using norm_sub_le (unit y) (unit x)
  have hb := (le_abs_self _).trans ((abs_real_inner_le_norm (y-x-r • e) (unit y-unit x)).trans
    (mul_le_mul (he.trans (mul_le_mul_of_nonneg_right hη hn.le)) h₂ (norm_nonneg _) (by positivity)))
  rw [inner_sub_left (y-x),real_inner_smul_left,inner_sub_right e] at hb
  have h₁ := chord hx hy
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hδ 2) hn.le
  have hh : (‖x‖+‖y‖)*δ^2/4 ≤ r*(point e y-point e x) := by unfold point; linarith
  by_contra! h
  have h₅ := mul_le_mul_of_nonneg_right hr' (show 0 ≤ δ^2/16 by positivity)
  have h₆ : 0 < r := by
    by_contra! ht
    rw [le_antisymm ht hr,zero_mul] at hh
    exact (show 0 < (‖x‖+‖y‖)*δ^2/4 by positivity).not_ge hh
  linarith [mul_lt_mul_of_pos_left h h₆]


lemma Forward.left (hf : Forward e η x y) (hη : η ≤ 1/8)
    (hd : 2*‖y‖ < ‖x‖) : point e x ≤ -1/32 := by
  have hx : x ≠ 0 := norm_pos_iff.mp ((by positivity : 0 ≤ 2*‖y‖).trans_lt hd)
  obtain ⟨r,hr,hr',he⟩ := hf
  have hc := (abs_le.mp (abs_real_inner_le_norm (y-x-r • e) (unit x))).1
  have hy := (le_abs_self _).trans (abs_real_inner_le_norm y (unit x))
  rw [inner_sub_left,inner_sub_left,real_inner_smul_left,pair_self hx,unit_norm hx,mul_one] at hc
  rw [unit_norm hx,mul_one] at hy
  have hb := he.trans (mul_le_mul_of_nonneg_right hη (by positivity))
  by_contra! h
  unfold point at h
  linarith [mul_le_mul_of_nonneg_left h.le hr,norm_nonneg y]

lemma Forward.right (hf : Forward e η x y) (hη : η ≤ 1/8)
    (hd : 2*‖x‖ < ‖y‖) : 1/32 ≤ point e y := by
  have hy : y ≠ 0 := norm_pos_iff.mp ((by positivity : 0 ≤ 2*‖x‖).trans_lt hd)
  obtain ⟨r,hr,hr',he⟩ := hf
  have hc := (le_abs_self _).trans (abs_real_inner_le_norm (y-x-r • e) (unit y))
  have hx := (le_abs_self _).trans (abs_real_inner_le_norm x (unit y))
  rw [inner_sub_left,inner_sub_left,real_inner_smul_left,pair_self hy,unit_norm hy,mul_one] at hc
  rw [unit_norm hy,mul_one] at hx
  have hb := he.trans (mul_le_mul_of_nonneg_right hη (by positivity))
  by_contra! h
  unfold point at h
  linarith [mul_le_mul_of_nonneg_left h.le hr,norm_nonneg x]

end IntervalChain
end STLC3
