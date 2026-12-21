/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.IntegratedShift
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

/-- Indices start at zero. The last subsidiary level is identically zero. -/
structure Chain (t : ι → ℝ) (Z : ℕ → ι → ℝ) (d : ℕ) (B : ℝ) : Prop where
  link : ∀ j < d, Link t (Z j) (Z (j+1)) B
  last : Z d = 0

def Bound (Z : ℕ → ι → ℝ) (d : ℕ) (N : ℝ) :=
  ∀ j < d, ∀ x, |Z j x| ≤ N

lemma Chain.bound (hc : Chain t Z d B) (hb : Bound Z d N) (hn : 0 ≤ N)
    (hk : k ≤ d) (x : ι) : |Z k x| ≤ N := by
  rcases hk.eq_or_lt with rfl|h
  · simpa [hc.last]
  exact hb _ h x

lemma interpolate_step (hδ : 0 < δ) (he : δ ≤ ε/2) (hn : 0 ≤ N)
    (hm : 0 ≤ M) (ht : δ * L ≤ 2 * (C*(M+B) + δ*ε/4*N) + B + δ*(δ*N+B)) :
    L ≤ ((2*C+1+δ)/δ)*(M+B) + ε*N := by
  apply le_of_mul_le_mul_left _ hδ
  rw [mul_add,← mul_assoc, mul_div_cancel₀ _ hδ.ne']
  linarith [mul_nonneg hδ.le hm,mul_le_mul_of_nonneg_left he (mul_nonneg hδ.le hn)]

/-- Uniform interpolation at one level. The constant is independent
of the time domain, cumulative clock, and number of subdivisions. -/
theorem interpolation (k : ℕ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [LinearOrder ι] {t : ι → ℝ} {Z : ℕ → ι → ℝ}
      {d : ℕ} {B M N : ℝ}, Normal t → Chain t Z d B → 0 ≤ B → 0 ≤ M → 0 ≤ N →
      (∀ x, |Z 0 x| ≤ M) → Bound Z d N → k < d →
      ∀ x, |Z k x| ≤ C*(M+B)+ε*N := by
  induction k generalizing ε with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro ι _ t Z d B M N ht hc hb hm hn h₀ hu hk x
    linarith [h₀ x,mul_nonneg hε.le hn]
  | succ k ih =>
    let δ := min (1/2) (ε/2)
    have hd : 0 < δ := lt_min (by norm_num) (half_pos hε)
    obtain ⟨C,hC,h⟩ := ih (show 0 < δ*ε/4 by positivity)
    refine ⟨(2*C+1+δ)/δ,by positivity,?_⟩
    intro ι _ t Z d B M N ht hc hb hm hn h₀ hu hk x
    have hk' := Nat.lt_of_succ_lt hk
    have hi := h ht hc hb hm hn h₀ hu hk'
    have hz := (hc.link k hk').next_bound (hc.link (k+1) hk) ht hi
      (hc.bound hu hn hk) hn hd (min_le_left _ _) x
    exact interpolate_step hd (min_le_right _ _) hn hm hz

end IntervalChain
end STLC3
