/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ShiftWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {ι : Type} [LinearOrder ι] {t f g h : ι → ℝ}
    {B M N A C L K δ ε : ℝ} {u v w : ι} {d i k : ℕ} {Z : ℕ → ι → ℝ}

/-- Quantitative integrated-speed estimates (ordered.tex). Values of
A arbitrarily close to zero are allowed. The second conclusion is in
contrapositive form, retaining the signs of the second member. -/
theorem estimates (d : ℕ) (hd : 1 < d) (hc : 1 ≤ C) :
    ∃ K δ : ℝ, 1 ≤ K ∧ 0 < δ ∧ ∀ {ι : Type} [LinearOrder ι]
      {t : ι → ℝ} {Z : ℕ → ι → ℝ} {A ε B : ℝ},
      Normal (fun x => t x/A) → 0 < A → A ≤ C → 0 ≤ B → ε ≤ δ →
      Triangular t Z d ε B →
        (∀ M, 0 ≤ M → (∀ x, |Z 0 x| ≤ M) →
          ∀ i < d, ∀ x, A^i*|Z i x| ≤ K*(M+B)) ∧
        (∀ M L u v, 0 ≤ M → 0 ≤ L → (∀ x, u ≤ x) → (∀ x, x ≤ v) →
          |Z 0 u| ≤ M → |Z 0 v| ≤ M →
          ((∀ x, Z 1 x ≤ L) ∨ (∀ x, -L ≤ Z 1 x)) →
          ∀ x, A*|Z 1 x| ≤ K*(M+A*L+B)) := by
  have hC : 0 < C := by linarith
  have hD : 1 ≤ C^d := one_le_pow₀ hc
  obtain ⟨K₁,δ₁,hk₁,hδ₁,hm⟩ := maximum d
  obtain ⟨K₂,δ₂,hk₂,hδ₂,hg⟩ := one_sign d (by omega)
  let K := max K₁ K₂
  have hk : 1 ≤ K := hk₁.trans (le_max_left _ _)
  refine ⟨K * C^d,min δ₁ δ₂ / C^d,one_le_mul_of_one_le_of_one_le hk hD,by positivity,?_⟩
  intro ι _ t Z A ε B ht ha he hb hε h
  have hu := weight_bound h.bounded A
  have hs := (bounded_size hu).2
  have hj (i : ℕ) (hi : i < d) (x : ι) :
      A^i*|Z i x| ≤ size (weight A Z) d := by
    simpa only [weight,abs_mul,abs_of_pos (pow_pos ha i)] using hs i hi x
  have hδ := (le_div_iff₀ (pow_pos hC d)).mp hε
  have hL (x z : ℝ) (hx : 0 ≤ x) (hz : 1 ≤ z) (hz' : z ≤ K) :
      z*(x+C^d*B) ≤ K*C^d*(x+B) := by
    rw [mul_assoc K, mul_add (C^d)]
    exact mul_le_mul hz' (add_le_add_left (le_mul_of_one_le_left hx hD) _)
      (by positivity) (by linarith)
  constructor
  · intro M hM h₀ i hi x
    have hu' := h.scaled ha hc he hb (hδ.trans (min_le_left _ _))
    have hy := hm ht (by positivity) hM hu hu' (by simpa [weight] using h₀)
    exact (hj i hi x).trans (hy.trans (hL M K₁ hM hk₁ (le_max_left _ _)))
  intro M L u v hM h₀ h₁ h₂ h₃ h₄ hz x
  have hu' := h.scaled ha hc he hb (hδ.trans (min_le_right _ _))
  have hw : (∀ x, weight A Z 1 x ≤ A*L) ∨ (∀ x, -(A*L) ≤ weight A Z 1 x) := by
    simp only [weight,pow_one,← mul_neg]
    exact hz.imp (fun h x => mul_le_mul_of_nonneg_left (h x) ha.le)
      (fun h x => mul_le_mul_of_nonneg_left (h x) ha.le)
  have hy := hg ht (by positivity) hM (mul_nonneg ha.le h₀) hu hu' h₁ h₂
    (by simpa [weight] using h₃) (by simpa [weight] using h₄) hw
  simpa only [pow_one] using (hj 1 hd x).trans
    (hy.trans (hL (M+A*L) K₂ (by positivity) hk₂ (le_max_right _ _)))

end IntervalChain
end STLC3
