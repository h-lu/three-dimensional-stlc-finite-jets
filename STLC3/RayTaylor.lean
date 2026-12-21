/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlopeBound
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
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

lemma power_error (k : ℚ) (hr : 0 < r) (hh : -h/r ≤ 1) :
    r*((r+h)^(k:ℝ)-r^(k:ℝ)-(k:ℝ)*r^((k:ℝ)-1)*h) =
      r^(k:ℝ)*h*(psi k (-h/r) - psi k 0) := by
  by_cases he : h = 0
  · simp [he]
  have hz : -h/r ≠ 0 := div_ne_zero (neg_ne_zero.mpr he) hr.ne'
  have ht : (1- -h/r)*r = r+h := by field_simp; ring
  have hq := Real.mul_rpow (z := (k:ℝ)) (sub_nonneg.mpr hh) hr.le
  rw [ht] at hq
  rw [hq,Real.rpow_sub hr,Real.rpow_one,psi,ite_eq_right hz,psi,ite_eq_left rfl]
  field_simp
  ring

def RayTaylor (f g : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0:ℝ), DifferentiableAt ℝ f r ∧
    r*|f (r+g r)-f r-deriv f r*g r| ≤ ε*(g r)^2

lemma tay_power (hk : 1 < k) (c : ℝ)
    (hg : Tendsto (fun r => -g r/r) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    RayTaylor (fun r => c*r^(k:ℝ)) g := by
  intro ε hε
  obtain ⟨C,hC,he⟩ := psi_local hk.le 0
  have hh := (power_zero (sub_pos.mpr (show (1:ℝ) < k by exact_mod_cast hk))).const_mul (|c| *C)
  rw [mul_zero] at hh
  filter_upwards [hg.eventually he,hg.eventually_le_const one_pos,hh.eventually_le_const hε,
    self_mem_nhdsWithin] with r he hu h hr
  change 0 < r at hr
  have hd := (Real.hasDerivAt_rpow_const (p := (k:ℝ)) (Or.inl hr.ne')).const_mul c
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv,show c*(r+g r)^(k:ℝ) - c*r^(k:ℝ) - c*((k:ℝ)*r^((k:ℝ)-1))*g r =
      c*((r+g r)^(k:ℝ)-r^(k:ℝ)-(k:ℝ)*r^((k:ℝ)-1)*g r) by ring,abs_mul,
    mul_left_comm,← abs_of_pos hr,← abs_mul]
  simp only [abs_of_pos hr]
  rw [power_error k hr hu,abs_mul,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hr _)]
  rw [sub_zero,abs_div,abs_neg,abs_of_pos hr] at he
  calc
    _ ≤ |c| *(r^(k:ℝ)*|g r| *(C*(|g r|/r))) := by gcongr
    _ = |c| *C*r^((k:ℝ)-1)*(g r)^2 := by
      rw [Real.rpow_sub hr,Real.rpow_one,← sq_abs]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg _)

lemma RayTaylor.add (hf : RayTaylor f g) {u : ℝ → ℝ} (hu : RayTaylor u g) :
    RayTaylor (fun r => f r+u r) g := by
  intro ε hε
  filter_upwards [hf _ (half_pos hε),hu _ (half_pos hε)] with r hf hu
  refine ⟨hf.1.add hu.1,?_⟩
  rw [(hf.1.hasDerivAt.fun_add hu.1.hasDerivAt).deriv,
    show f (r+g r)+u (r+g r)-(f r+u r)-(deriv f r+deriv u r)*g r =
      (f (r+g r)-f r-deriv f r*g r)+(u (r+g r)-u r-deriv u r*g r) by ring]
  by_cases hr : 0 ≤ r
  · exact (mul_le_mul_of_nonneg_left (abs_add_le ..) hr).trans (by linarith only [hf.2,hu.2])
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hr) (abs_nonneg _)).trans (by positivity)

lemma taylor_U (H : ContactSequence A) (i : ℕ)
    (hg : Tendsto (fun r => -g r/r) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    RayTaylor (H.U i) g := by
  have hp : RayTaylor (H.P i) g := by
    induction i with
    | zero =>
      rw [H.start]
      intro ε hε
      exact Eventually.of_forall fun _ => ⟨differentiableAt_const _, by
        simp only [deriv_const,zero_mul,sub_zero,abs_zero,mul_zero]
        positivity⟩
    | succ i ih => rw [H.step]; exact ih.add (tay_power (H.gt i) _ hg)
  exact hp.add (tay_power (H.gt i) _ hg)


end ContactSequence

end Study
end System
end STLC3
