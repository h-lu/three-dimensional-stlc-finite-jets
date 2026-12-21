/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MotionWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion

variable {ι : Type*} [Fintype ι] {m : ℕ} {v : ι → Input m}
    {a b : Coeff ι} {X : System m} {l A : ℝ} {x y : State}

def trace (hv : ∀ i, InCube (v i)) (X : System m) (a b : Coeff ι) (l : ℝ)
    (x : State) := path hv X (weights a b l x,x)

def shift (hv : ∀ i, InCube (v i)) (X : System m) (a b : Coeff ι) (l : ℝ)
    (x : State) := delta hv X (weights a b l x) x

/-- The radius and coefficient are uniform over both continuous profiles.
The factor |l| holds also across the nonsmooth point of the state norm. -/
theorem shift_estimate (hv : ∀ i, InCube (v i)) (X : System m) (hA : 0 < A) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ᶠ l in 𝓝 (0:ℝ), ∀ {a b : Coeff ι},
      Parts X v A a b → shift hv X a b l 0 = 0 ∧
        ∀ {x y : State}, ‖x‖ < r → ‖y‖ < r →
          ‖shift hv X a b l x - shift hv X a b l y‖ ≤ C*|l| * ‖x-y‖ := by
  obtain ⟨K,r,hK,hr,hu⟩ := uniform_delta hv X
  obtain ⟨s,hs,hs'⟩ := Metric.eventually_nhds_iff_ball.mp (slow_zero hv X)
  have ht : ∀ᶠ l in 𝓝 (0:ℝ), |l| * (2*A) < min r s := by
    exact (show ContinuousAt (fun l : ℝ => |l| * (2*A)) 0 by fun_prop).eventually
      (gt_mem_nhds (by simpa using lt_min hr hs))
  refine ⟨K*(3*A),min 1 r,by positivity,by positivity,?_⟩
  filter_upwards [ht] with l hl a b h
  have hw (x : State) (hx : ‖x‖ ≤ 1) := (h.weight_bound l hx).trans_lt hl
  constructor
  · have h₀ := hs' (weights a b l 0) (by
      rw [mem_ball,dist_zero_right]
      exact (lt_min_iff.mp (hw 0 (by simp))).2) (h.weight_zero l)
    simp [shift,delta,h₀]
  intro x y hx hy
  obtain ⟨hx₁,hx₂⟩ := lt_min_iff.mp hx
  obtain ⟨hy₁,hy₂⟩ := lt_min_iff.mp hy
  refine (hu (lt_min_iff.mp (hw _ hx₁.le)).1 (lt_min_iff.mp (hw _ hy₁.le)).1 hx₂ hy₂).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (h.weight_lip l x y)
    (mul_le_mul_of_nonneg_right (h.weight_bound l hx₁.le) (norm_nonneg _))) hK.le).trans_eq ?_
  ring

lemma distance_bound {hv : ∀ i, InCube (v i)} {C : ℝ}
    (h : ‖shift hv X a b l x‖ ≤ C*|l| * ‖x‖) (t : ℝ) :
    ‖Average.extPath (trace hv X a b l x) t - x‖ ≤ C*|l| * ‖x‖ :=
  ((shift hv X a b l x).norm_coe_le_norm _).trans h

lemma comparable {hv : ∀ i, InCube (v i)} {C : ℝ}
    (h : ‖shift hv X a b l x‖ ≤ C*|l| * ‖x‖) (hl : C*|l| ≤ 1/2) (t : ℝ) :
    ‖x‖ ≤ 2*‖Average.extPath (trace hv X a b l x) t‖ := by
  have hh := (distance_bound h t).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  rw [norm_sub_rev] at hh
  linarith only [hh,norm_le_norm_sub_add x (Average.extPath (trace hv X a b l x) t)]

end Motion
end STLC3
