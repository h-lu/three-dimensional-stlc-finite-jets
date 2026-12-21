/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PeakSmall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation
variable {α β : Type} {U : Ultrafilter α} {V : Ultrafilter β}
    {x y z s t c d m : ℝ}
    {i : α} {r : β} {T : β → Track} {Y : α × β → Track}

variable {D : β → Row} {R : Row} {δ η ρ τ C w b k : ℝ}
    {p q : Pair} {r₀ : ℝ → Pair}

variable {M : Pattern} {d : β → ℝ}

variable {rev : Bool} {γ : ℝ}


def Rapid (V : Ultrafilter β) (D : β → Row) :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ z in box V ℝ, ∀ x ∈ (D z.1).band z.2,
    γ*(D z.1).margin z.2 x ≤ |(D z.1).clockLine z.2 x|

lemma not_rapid (h : ¬ Rapid V D) (hg : 0 < γ) {P : β × ℝ → Prop}
    (hp : ∀ᶠ z in box V ℝ, P z) :
    ∀ᶠ i in V, ∃ t : ℝ, P (i,t) ∧ ∃ x ∈ (D i).band t,
      |(D i).clockLine t x| < γ*(D i).margin t x := by
  obtain ⟨a,ha,hh⟩ := box_bound hp
  by_contra hn
  have hf := Ultrafilter.eventually_not.mpr hn
  apply h
  refine ⟨γ,hg,box_of_bound a ha ?_⟩
  filter_upwards [hf,hh] with i hi hh t ht x hx
  exact le_of_not_gt fun he => hi ⟨t,hh t ht,x,hx,he⟩

lemma stationary_gain {a f g u v L d K : ℝ}
    (hη : 0 < η) (hc : γ ≤ η/2) (hK : 0 < K)
    (hk : K*γ ≤ 1/2) (hu : |u| ≤ K) (hv : |v| ≤ K)
    (hd : 0 < d) (hm : d/4 ≤ v*f-g) (hl : v*f-g ≤ L/4)
    (ha : L/4 ≤ u*f-a) (hf : |f| < γ*(v*f-g)) :
    0 ≤ -a ∧ d/8 ≤ -g ∧ |f| ≤ η*(-g) := by
  have hp : 0 ≤ v*f-g := by linarith
  have h₁ : |u*f| ≤ 1/2*(v*f-g) := by
    rw [abs_mul]
    exact (mul_le_mul hu hf.le (abs_nonneg _) hK.le).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hk hp)
  have h₂ : |v*f| ≤ 1/2*(v*f-g) := by
    rw [abs_mul]
    exact (mul_le_mul hv hf.le (abs_nonneg _) hK.le).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hk hp)
  have h₃ : 1/2*(v*f-g) ≤ -g := by linarith only [(abs_le.mp h₂).2]
  refine ⟨by linarith only [hp,ha,hl,(abs_le.mp h₁).2],by linarith only [h₃,hm],?_⟩
  apply hf.le.trans
  apply (mul_le_mul_of_nonneg_right hc hp).trans
  linarith only [mul_le_mul_of_nonneg_left h₃ hη.le]

end Comparison
end STLC3
