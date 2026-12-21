/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RayTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

open Tame.Radius
variable {j k β : ℚ} {ε η : ℝ}

namespace ContactSequence
variable {H : ContactSequence A} {i l n : ℕ} {c : ℝ}

variable {M : Move} {K L δ γ s : ℝ}

lemma taylor_both (H : ContactSequence A) (i : ℕ) {j : ℕ} (hj : 1 < j) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ h : ℝ, |h| = r^j →
      r*|H.U i (r+h)-H.U i r-deriv (H.U i) r*h| ≤ (r^j)^2 := by
  have ht : Tendsto (fun r : ℝ => r^j/r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hh : Tendsto (fun r : ℝ => r^j) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [zero_pow (by omega : j ≠ 0)] using
        (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).pow j
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [pow_succ,mul_div_cancel_right₀ _ (ne_of_gt hr)]
  have h₁ := H.taylor_U i (g := fun r => r^j)
    (by simpa only [neg_zero,neg_div] using ht.neg)
  have h₂ := H.taylor_U i (g := fun r => -r^j) (by simpa only [neg_neg])
  filter_upwards [h₁ 1 one_pos,h₂ 1 one_pos] with r h₁ h₂ h hh
  rcases le_total 0 h with hp|hp
  · rw [abs_of_nonneg hp] at hh
    rw [hh]
    simpa only [one_mul] using h₁.2
  rw [abs_of_nonpos hp,neg_eq_iff_eq_neg] at hh
  rw [hh]
  simpa only [neg_sq,one_mul] using h₂.2

lemma gap_both {j : ℕ} (hj : 1 < j) (hR : 0 < R)
    (he : ∀ᶠ q in 𝓝[>] (0:ℝ), f q - g q < q^(2*j+1)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ h : ℝ, |h| = r^j →
      r+h ∈ Ioo 0 R ∧ f (r+h)-g (r+h) ≤ (r^j)^2 := by
  obtain ⟨δ,hδ,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (he.and (Ioo_mem_nhdsGT hR))
  have hp := power_lt (show (1:ℝ) < j by exact_mod_cast hj) 1
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hs := ht.const_mul ((2:ℝ)^(2*j+1))
  rw [mul_zero] at hs
  filter_upwards [hp,hs.eventually_le_const one_pos,Ioo_mem_nhdsGT (half_pos hδ)]
    with r hp hs hr h hq
  rw [Real.rpow_natCast,Real.rpow_one,one_mul] at hp
  have hv := abs_le.mp hq.le
  have h₁ : 0 < r+h := by linarith only [hv.1,hp]
  have h₂ : r+h ≤ 2*r := by linarith only [hv.2,hp]
  have h₃ := hh (show r+h ∈ Ioo 0 δ from ⟨h₁,h₂.trans_lt (by linarith only [hr.2])⟩)
  refine ⟨h₃.2,h₃.1.le.trans ((pow_le_pow_left₀ h₁.le h₂ _).trans ?_)⟩
  rw [mul_pow,pow_succ r,Nat.mul_comm 2 j,pow_mul]
  rw [Nat.mul_comm 2 j] at hs
  nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (r^j))]

lemma step_cost (k n : ℕ) (hr : r ∈ Ioo (0:ℝ) (1/3)) :
    ((r^n)⁻¹+2)*r^(n+k+2) ≤ r*r^k := by
  have hp := pow_pos hr.1 n
  have hk := pow_le_one₀ hr.1.le (show r ≤ 1 by linarith [hr.2]) (n := n)
  calc
    _ = (1+2*r^n)*r*(r*r^k) := by rw [pow_add,pow_add]; field_simp
    _ ≤ 1*(r*r^k) := mul_le_mul_of_nonneg_right
      (by nlinarith only [mul_le_mul_of_nonneg_right hk hr.1.le,hr.2]) (by have := hr.1; positivity)
    _ = _ := one_mul _



lemma step_derivative (hs : A.Support M t r (f r) a K δ)
    (hr : r ∈ Ioc (0:ℝ) 1) (hd : 0 < d) (hδ : d ≤ δ)
    (ht : ∀ h, |h| = d → r*|f (r+h)-f r-deriv f r*h| ≤ d^2)
    (hg : ∀ h, |h| = d → ∀ y, A.Link M t r (f r) (r+h) y → f (r+h)-y ≤ d^2)
    (he : (K+2)*d ≤ r*b) : |deriv f r-a| ≤ b := by
  have hu : ∀ h, |h| = d → r*(deriv f r-a)*h ≤ r*b*d := by
    intro h hh
    obtain ⟨w,hw,hq⟩ := hs.move (hh.le.trans hδ)
    rw [hh] at hq
    have h₁ := (mul_le_mul_of_nonneg_left (neg_le_abs _) hr.1.le).trans (ht h hh)
    have h₂ := (mul_le_mul_of_nonneg_left (le_abs_self _) hr.1.le).trans hq
    have h₃ := (mul_le_mul_of_nonneg_left (hg h hh w hw) hr.1.le).trans
      (mul_le_of_le_one_left (sq_nonneg d) hr.2)
    linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right he hd.le]
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ hr.1
    apply le_of_mul_le_mul_right _ hd
    linarith only [hu (-d) (by rw [abs_neg,abs_of_pos hd])]
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_right (hu d (abs_of_pos hd)) hd) hr.1

end ContactSequence

end Study
end System
end STLC3
