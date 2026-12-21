/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RateReturn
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

lemma Neutral.below (hn : A.Neutral f) (ha : A.Valid X) (hf : Puiseux f)
    (hu : A.Upper U) (hU : Puiseux U) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), f x ≤ U x :=
  (one.dichotomy hf.known hU.known).resolve_right fun h => hn.1 (hu.mono ha hU hf h)

lemma Neutral.above (hn : A.Neutral f) (ha : A.Valid X) (hf : Puiseux f)
    (hd : A.Lower D) (hD : Puiseux D) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), D x ≤ f x :=
  (one.dichotomy hD.known hf.known).resolve_right fun h => hn.2 (hd.mono ha hD hf h)

def Bracket (A : Study) (β : ℚ) :=
  1 < β ∧ A.Upper (fun r => r^(β:ℝ)) ∧ A.Lower (fun r => -r^(β:ℝ))

lemma Neutral.bound (hn : A.Neutral f) (ha : A.Valid X) (hf : Puiseux f)
    (h : A.Bracket β) : ∀ᶠ x in 𝓝[>] (0:ℝ), |f x| ≤ x^(β:ℝ) := by
  have hp := Puiseux.power (zero_lt_one.trans h.1)
  filter_upwards [hn.below ha hf h.2.1 hp,hn.above ha hf h.2.2 hp.neg] with x hx hy
  exact abs_le.mpr ⟨hy,hx⟩

lemma higher_contact {c : ℝ} (hjk : j < k)
    (h : ∀ᶠ x in 𝓝[>] (0:ℝ), |g x-f x| ≤ c*x^(k:ℝ)) :
    Tendsto (fun x => (g x-f x)/x^(j:ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have ht := (power_zero (sub_pos.mpr (by exact_mod_cast hjk : (j:ℝ) < k))).const_mul c
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [h,self_mem_nhdsWithin] with x he hx
  change 0 < x at hx
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (Real.rpow_pos_of_pos hx _),Real.rpow_sub hx,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right he (Real.rpow_pos_of_pos hx _).le

/-- The rate exponent must be at least the horizontal correction exponent.
This also rules out zero and negative orders. -/
theorem HasRate.ge_bracket (hh : A.HasRate f k) (ha : A.Valid X) (hf : Puiseux f)
    (hn : A.Neutral f) (ho : A.frame.Oriented X) (hX : X.drift 0 = 0)
    (hfail : ¬ X.PowerBall) (h : A.Bracket β) : β ≤ k := by
  by_contra! hk
  have hβ := zero_lt_one.trans h.1
  obtain ⟨j,hj,hj'⟩ := exists_between (max_lt hβ hk)
  have hp := Puiseux.power hβ
  have ht := hn.bound ha hf h
  apply hh.no_close ha hf hn ho hX hfail (lt_of_le_of_lt (le_max_left ..) hj)
    (lt_of_le_of_lt (le_max_right ..) hj) hp hp.neg h.2.1 h.2.2
  · apply higher_contact (c := 2) hj'
    filter_upwards [ht] with x hx
    obtain ⟨hl,hu⟩ := abs_le.mp hx
    exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
  · apply higher_contact (c := 2) hj'
    filter_upwards [ht] with x hx
    obtain ⟨hl,hu⟩ := abs_le.mp hx
    exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

end Study
end System
end STLC3
