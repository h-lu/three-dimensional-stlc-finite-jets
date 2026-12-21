/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NeutralRange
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

variable {c H M : ℝ}

lemma power_diff (hk : 0 < k) (he : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ p q t : ℝ, 0 < p → 0 < q → ε*|p-q| ≤ t*max p q →
      |p^(k:ℝ) - q^(k:ℝ)| ≤ M*t*(max p q)^(k:ℝ) := by
  obtain ⟨_,H,_,hH,hs⟩ := power_secants hk
  have hu {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (hle : p ≤ q)
      (hh : ε*|p-q| ≤ t*max p q) :
      |p^(k:ℝ) - q^(k:ℝ)| ≤ H/ε*t*(max p q)^(k:ℝ) := by
    obtain ⟨hd,he'⟩ := inner_diff hp.le hle hq
    have hv := (hs _ hq _ hd).2
    rw [he'] at hv
    rw [max_eq_right hle,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hle)] at hh
    rw [max_eq_right hle,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
      (Real.rpow_le_rpow hp.le hle (by exact_mod_cast hk.le : (0:ℝ) ≤ k)))]
    apply hv.trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hq (k:ℝ)).le
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by
      rw [div_le_div_iff₀ hq he,mul_comm]; exact hh) hH.le
  refine ⟨H/ε,by positivity,?_⟩
  intro p q t hp hq ht
  rcases le_total p q with h₁|h₁
  · exact hu hp hq h₁ ht
  rw [abs_sub_comm,max_comm] at ht ⊢
  exact hu hq hp h₁ ht

lemma Range.shift_gain (h : A.Range X R C b r) (hk : 0 < k)
    (ht : t ∈ Icc 0 r) (hp : p ∈ Icc 0 r) (hq : q ∈ Icc 0 r)
    (hz : |f p| ≤ r) (hw : |f q| ≤ r)
    (hu : |shift f k c p| ≤ r) (hv : |shift f k c q| ≤ r)
    (hc : |c| ≤ H)
    (hd : |p^(k:ℝ)-q^(k:ℝ)| ≤ M*t*(max p q)^(k:ℝ)) :
    A.gainAt (shift f k c) t p q ≤ A.gainAt f t p q +
      (M+2*A.slopeCost C)*H*t*(max p q)^(k:ℝ) := by
  have hh := h.change ht hp hq hu hv hz hw
  have hh₀ := (abs_nonneg _).trans hc
  have hb (z : ℝ) (hz : 0 ≤ z) (hle : z ≤ max p q) :
      |f z - shift f k c z| ≤ H*(max p q)^(k:ℝ) := by
    rw [shift,sub_add_cancel_left,abs_neg,abs_mul,abs_of_nonneg (Real.rpow_nonneg hz _)]
    exact mul_le_mul hc (Real.rpow_le_rpow hz hle (by exact_mod_cast hk.le : (0:ℝ) ≤ k))
      (Real.rpow_nonneg hz _) hh₀
  have hl := mul_le_mul_of_nonneg_left
    (add_le_add (hb p hp.1 (le_max_left ..)) (hb q hq.1 (le_max_right ..)))
    (mul_nonneg h.slope_nonneg ht.1)
  have h₁ := mul_le_mul hc hd (abs_nonneg _) hh₀
  rw [← abs_mul] at h₁
  have h₂ := neg_le_abs (c*(p^(k:ℝ)-q^(k:ℝ)))
  unfold residue shift at hh
  unfold shift at hl
  unfold gainAt shift
  linarith only [hh,hl,h₁,h₂]

end Study
end System
end STLC3
