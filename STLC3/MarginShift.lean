/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MarginOrder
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
variable {j k β : ℚ} {ε η : ℝ} {U D : ℝ → ℝ}

/-- The constants and the allowed budgets are chosen before the
size of the coefficient. The radius threshold may depend on it. -/
theorem Valid.shift_loss (ha : A.Valid X) (hf : Puiseux f) (hk : 0 < k) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ v : ℝ, 0 ≤ v →
      ∀ᶠ q in 𝓝[>] (0:ℝ), ∀ d ∈ Ioc (0:ℝ) 1,
        c*v*q^(k:ℝ)*d ≤ A.outward f ε q d - A.outward (shift f k (-v)) ε q d ∧
        A.outward f ε q d - A.outward (shift f k (-v)) ε q d ≤ K*v*q^(k:ℝ)*d := by
  obtain ⟨c,K,hc,hK,he⟩ := power_secants hk
  obtain ⟨R,C,b,r,h⟩ := ha.range
  refine ⟨c/2,K+c,half_pos hc,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT h.radius,h.small_slope (by positivity : 0 < c/4)]
    with ε hε hs v hv
  let g := shift f k (-v)
  have hg : Puiseux g := shift_puiseux hf hk _
  filter_upwards [small_height hf h.radius,small_height hg h.radius,Ioo_mem_nhdsGT h.radius]
    with q hz hu hq d hd
  have hd' : d ∈ Icc (0:ℝ) 1 := ⟨hd.1.le,hd.2⟩
  have hp := inner_mem hq.1 hd'
  have ht := (mul_le_of_le_one_right hε.1.le hd.2).trans hε.2.le
  have hq' := right_mem_Icc.mpr hq.1.le
  have htime := mul_nonneg hε.1.le hd.1.le
  have hm := h.change_abs ⟨htime,ht⟩ ⟨hp.1,hp.2.trans hq.2.le⟩ ⟨hq.1.le,hq.2.le⟩
    (hz _ hp) (hz _ hq') (hu _ hp) (hu _ hq')
  have hl (x : ℝ) (hx : x ∈ Icc 0 q) : |g x-f x| ≤ v*q^(k:ℝ) := by
    rw [show g x = f x + -v*x^(k:ℝ) from rfl,add_sub_cancel_left,neg_mul,abs_neg,
      abs_of_nonneg (mul_nonneg hv (Real.rpow_nonneg hx.1 _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hx.2
      (by exact_mod_cast hk.le : (0:ℝ) ≤ k)) hv
  have hu' := mul_le_mul_of_nonneg_left (add_le_add (hl _ hp) (hl _ hq'))
    (mul_nonneg h.slope_nonneg htime)
  have hs' := mul_le_mul_of_nonneg_right hs
    (mul_nonneg hd.1.le (mul_nonneg hv (Real.rpow_nonneg hq.1.le (k:ℝ))))
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hm.trans hu')
  obtain ⟨h₃,h₄⟩ := he _ hq.1 d hd'
  unfold residue g shift at h₁ h₂
  unfold outward shift
  have h₅ := mul_nonneg (mul_nonneg (mul_nonneg hc.le hv)
    (Real.rpow_nonneg hq.1.le (k:ℝ))) hd.1.le
  constructor
  · linarith only [h₁,hs',mul_le_mul_of_nonneg_left h₃ hv]
  · linarith only [h₂,hs',h₅,mul_le_mul_of_nonneg_left h₄ hv]

end Study
end System
end STLC3
