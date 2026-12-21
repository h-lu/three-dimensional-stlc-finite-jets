/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.EntryUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace PrefixForm

variable {ι α E : Type*} [Fintype α] [Fintype ι] [LinearOrder α] [LinearOrder ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The variables are abstract cuts and ordered pairs. D is the
diagonal bracket term including intervening contributions. -/
def Formula (H : α → α → ℝ) (p : α → ι) (D σ C Ch : α → ℝ)
    (B Bh : ι → ℝ) (Z : ι → E →L[ℝ] ℝ) (k : ι → E) (L : α → E →L[ℝ] ℝ) :=
  ∀ i j, i ≤ j → H i j = (if i = j then D i else 0)
    - σ j * (σ i * Bh (p i) + Ch i)
    - (σ i * B (p i) + C i) * (σ j * Z (p j) (k (p i)) + L j (k (p i)))

variable {l t d : ι → ℝ} {k dk : ι → E} {k₀ : E} {Z : E →L[ℝ] ℝ}
    {z : ι → E →L[ℝ] ℝ} {H : α → α → ℝ} {p : α → ι}
    {D σ C Ch : α → ℝ} {L : α → E →L[ℝ] ℝ} {K A S : ℝ}

/-- Quantitative form of the upper estimate in Appendix N. Neither
K nor the number of indices depends on S. In particular S can diverge. -/
theorem upper (hK : 1 ≤ K) (hA : 0 ≤ A) (hS : 1 ≤ S)
    (hl : ∀ i, 0 ≤ l i) (hm : Monotone l) (ht : ∀ i, 0 ≤ t i)
    (hd : ∀ i, 0 ≤ d i) (hc : ∀ i, l i * t i ≤ K*d i)
    (hk : ∀ i, ‖k i‖ ≤ K) (hdk : ∀ i, ‖dk i‖ ≤ K*t i)
    (hz : ∀ i, ‖z i‖ ≤ K*t i) (hZ : ‖Z‖ * (2*K*K) ≤ 1/2)
    (hT : ∑ i, t i ≤ 1) (hsmall : 2*K*K*K*(∑ i, t i) ≤ 1/8)
    (hstart : ∀ i, k i = k₀ + before dk i) (hrow : ∀ i, ‖Z - after z i‖ ≤ K)
    (hL : ∀ j, ‖L j‖ ≤ K) (hcost : ∀ j, l (p j) * ‖L j‖ ≤ K*A)
    (hC : ∀ j, |C j| ≤ A) (hCh : ∀ j, |Ch j| ≤ K*A) (hσ : ∀ j, |σ j| ≤ K*S)
    (hp : Monotone p) (hs : ∀ i j, H i j = H j i)
    (he : Formula H p D σ C Ch (before fun i => l i * t i)
      (before d) (fun i => Z - after z i) k L) (x : α → ℝ) :
    eval H x ≤ (∑ i, (x i)^2 * D i) +
      (Fintype.card α : ℝ) * (4*((K*K)^2*A*S)) * (∑ i, (x i)^2) := by
  have hn := zero_le_one.trans hK
  have hKK := le_mul_of_one_le_right hn hK
  have h₁ (j) := (hσ j).trans (mul_le_mul_of_nonneg_right hKK (zero_le_one.trans hS))
  have h₂ (j) := (hCh j).trans (mul_le_mul_of_nonneg_right hKK hA)
  have hpsd := matrix_nonneg hl hm ht hd hn hc hk hdk hz hZ hT hsmall p
  rw [← pairKernel_eq hstart] at hpsd
  refine diagonal_upper (σ := σ) (pairKernel_symm _ _ _ _) hpsd hs ?_ x
  intro i j hij
  have h₃ := row_bound (hrow (p j)) (hk (p i))
  have h₄ := row_bound (hL j) (hk (p i))
  obtain ⟨ha,hb,hb'⟩ := prefix_price hl hm ht (p i)
  have hb₀ := ha.trans hb
  have hu := (hb'.trans (mul_le_of_le_one_right (hl _) hT)).trans (hm (hp hij))
  let B := before (fun a => l a * t a) (p i)
  have h₅ : |B * L j (k (p i))| ≤ K*K*A := by
    rw [abs_mul,abs_of_nonneg hb₀]
    have hh := row_bound (u := L j) le_rfl (hk (p i))
    refine (mul_le_mul hu hh (abs_nonneg _) (hl _)).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (hcost j) hn).trans_eq (by ring)
  rw [he i j hij,pairKernel,min_eq_left (hp hij),max_eq_right (hp hij)]
  convert entry_bound (B' := before d (p i)) hA hS (hK.trans hKK) (h₁ i) (h₁ j)
    (hC i) (h₂ i) h₃ h₄ h₅ using 2
  unfold B
  ring

end PrefixForm
end STLC3
