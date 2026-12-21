/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DiagonalUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace PrefixForm

lemma abs_prod {u v a b : ℝ} (hu : |u| ≤ a) (hv : |v| ≤ b) : |u*v| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)

lemma abs_four {a b c d k : ℝ} (ha : |a| ≤ k) (hb : |b| ≤ k)
    (hc : |c| ≤ k) (hd : |d| ≤ k) : |-(a+b+c+d)| ≤ 4*k := by
  rw [abs_neg,abs_le]
  obtain ⟨ha,ha'⟩ := abs_le.mp ha
  obtain ⟨hb,hb'⟩ := abs_le.mp hb
  obtain ⟨hc,hc'⟩ := abs_le.mp hc
  obtain ⟨hd,hd'⟩ := abs_le.mp hd
  constructor <;> linarith

lemma entry_bound {B B' C C' Z L u v A S K : ℝ}
    (hA : 0 ≤ A) (hS : 1 ≤ S) (hK : 1 ≤ K)
    (hu : |u| ≤ K*S) (hv : |v| ≤ K*S)
    (hc : |C| ≤ A) (hc' : |C'| ≤ K*A) (hz : |Z| ≤ K) (hl : |L| ≤ K) (hb : |B*L| ≤ K*A) :
    |-v*(u*B'+C') - (u*B+C)*(v*Z+L) + u*v*(B'+B*Z)| ≤ 4*(K^2*A*S) := by
  rw [show -v*(u*B'+C') - (u*B+C)*(v*Z+L) + u*v*(B'+B*Z) =
    -(v*C' + u*(B*L) + C*(v*Z) + C*L) by ring]
  apply abs_four
  · exact (abs_prod hv hc').trans_eq (by ring)
  · exact (abs_prod hu hb).trans_eq (by ring)
  · exact (abs_prod hc (abs_prod hv hz)).trans_eq (by ring)
  · have he := mul_le_mul hK hS (by norm_num) (zero_le_one.trans hK)
    have h₀ := mul_nonneg hA (zero_le_one.trans hK)
    exact (abs_prod hc hl).trans
      ((le_mul_of_one_le_right h₀ (by simpa using he : 1 ≤ K*S)).trans_eq (by ring))

variable {ι α E : Type*} [Fintype α] [Fintype ι] [LinearOrder α] [LinearOrder ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def pairKernel (B Bh : ι → ℝ) (Z : ι → E →L[ℝ] ℝ) (k : ι → E) (i j : ι) :=
  Bh (min i j) + B (min i j) * Z (max i j) (k (min i j))

omit [Fintype α] [Fintype ι] [LinearOrder α] in
lemma pairKernel_symm (B Bh : ι → ℝ) (Z : ι → E →L[ℝ] ℝ) (k : ι → E) (i j : ι) :
    pairKernel B Bh Z k i j = pairKernel B Bh Z k j i := by
  rw [pairKernel,pairKernel,min_comm,max_comm]

omit [Fintype α] [LinearOrder α] in
lemma pairKernel_eq {k dk : ι → E} {k₀ : E} (he : ∀ i, k i = k₀ + before dk i)
    (b d : ι → ℝ) (Z : E →L[ℝ] ℝ) (z : ι → E →L[ℝ] ℝ) :
    pairKernel (before b) (before d) (fun i => Z - after z i) k =
      matrix d (jump b k dk) Z z := by
  funext i j
  rw [pairKernel,matrix,before_jump he,map_smul,smul_eq_mul]

end PrefixForm
end STLC3
