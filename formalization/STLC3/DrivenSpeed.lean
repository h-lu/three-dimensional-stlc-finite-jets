/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DrivenChain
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
    {Z : ℕ → ℝ → E} {α G Q : ℝ → ℝ} {d i : ℕ}
    {a b C e H K L M δ ε η ρ A : ℝ}


def SpeedBounds (Y : ℕ → ℝ → ℝ) (α : ℝ → ℝ) (a b A K ε B : ℝ) :=
  (∀ M L, 0 ≤ M → 0 ≤ L → |Y 0 a| ≤ M → |Y 0 b| ≤ M →
    ((∀ t ∈ Icc a b, Y 1 t ≤ L) ∨ (∀ t ∈ Icc a b, -L ≤ Y 1 t)) →
    A*|Y 1 b| ≤ K*(M+A*L+B)) ∧
  ∀ M, 0 ≤ M → (∀ t ∈ Icc a b, |Y 0 t| ≤ M) →
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
    |Y 0 y-Y 0 x| ≤ ((∫ t in x..y, α t)/A)*(K*(M+B)) + (ε*M+B)

theorem speed_bounds (hd : 1 < d) {D : ℝ} (hD : 1 ≤ D) :
    ∃ K δ : ℝ, 1 ≤ K ∧ 0 < δ ∧
      ∀ {Y : ℕ → ℝ → ℝ} {a b C e A : ℝ} {α G : ℝ → ℝ},
      Driven Y d α G C e a b → A = (∫ t in a..b, α t) →
      A ≤ D → C*(b-a) ≤ δ →
      SpeedBounds Y α a b A K (C*(b-a)) (penalty C e a b A (G b)) := by
  obtain ⟨K,δ,hK,hδ,hs⟩ := estimates d hd hD
  refine ⟨K,δ,hK,hδ,?_⟩
  intro Y a b C e A α G h he ha hε
  let B := penalty C e a b A (G b)
  have hB : 0 ≤ B := by unfold B; rw [he]; exact h.cost
  have ht : Triangular (clock a b α) (fun i => restrict a b (Y i)) d (C*(b-a)) B := by
    unfold B; rw [he]; exact h.triangular
  have hra : 0 ≤ A := he.symm ▸ h.mass
  have hkb : 0 ≤ K := by linarith
  let u : Icc a b := ⟨a,left_mem_Icc.mpr h.le⟩
  let v : Icc a b := ⟨b,right_mem_Icc.mpr h.le⟩
  have h₁ : 0 < d := by omega
  constructor
  · intro M L hM hL hu hv hw
    rcases hra.eq_or_lt with rfl|hp
    · rw [zero_mul]
      exact mul_nonneg hkb (add_nonneg (add_nonneg hM (by simp)) hB)
    have h₀ := normal_clock h.le h.alpha h.an he hp
    exact (hs h₀ hp ha hB hε ht).2 M L u v hM hL (fun t => t.property.1)
      (fun t => t.property.2) hu hv (hw.imp (fun hh t => hh _ t.property)
        (fun hh t => hh _ t.property)) v
  intro M hM hm x hx y hy hxy
  let X : Icc a b := ⟨x,hx⟩
  let Y₁ : Icc a b := ⟨y,hy⟩
  have hl := ht.link 0 h₁ M hM (fun k hk t => by
    rw [Nat.eq_zero_of_le_zero hk]
    exact hm _ t.property)
  have hc := clock_diff h.alpha X Y₁ hxy
  change clock a b α Y₁ - clock a b α X = ∫ t in x..y, α t at hc
  by_cases hz : (∫ t in x..y, α t) = 0
  · obtain ⟨N,hN⟩ := ht.bounded
    have hh := hl.diff (u := X) (v := Y₁) hxy (fun z _ => hN _ hd z)
    rw [hc,hz,zero_mul,zero_add] at hh
    rw [hz,zero_div,zero_mul,zero_add]
    exact hh
  have hp : 0 < A := by
    have hlow : 0 ≤ (∫ t in x..y, α t) := hc ▸ sub_nonneg.mpr (clock_mono h.alpha h.an hxy)
    have hhigh := intervalIntegral.integral_mono_interval hx.1 hxy hy.2
      (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) h.an) h.alpha
    exact lt_of_lt_of_le (hlow.lt_of_ne (Ne.symm hz)) (hhigh.trans_eq he.symm)
  have h₀ := normal_clock h.le h.alpha h.an he hp
  have hg := (hs h₀ hp ha hB hε ht).1 M hM (fun t => hm _ t.property) 1 hd
  have hh := hl.diff (u := X) (v := Y₁) (M := K*(M+B)/A) hxy (by
    intro z _
    apply (le_div_iff₀' hp).mpr
    simpa only [pow_one] using hg z)
  rw [hc,show (∫ t in x..y, α t)*(K*(M+B)/A) =
    (∫ t in x..y, α t)/A*(K*(M+B)) by ring] at hh
  exact hh

end IntervalChain
end STLC3
