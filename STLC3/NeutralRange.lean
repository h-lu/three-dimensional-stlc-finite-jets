/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SecantShift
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

def shift (f : ℝ → ℝ) (k : ℚ) (a : ℝ) (r : ℝ) := f r + a*r^(k:ℝ)

@[simp] lemma shift_zero (f : ℝ → ℝ) (k : ℚ) : shift f k 0 = f := by
  ext; simp [shift]

lemma shift_puiseux (hf : Puiseux f) (hk : 0 < k) (a : ℝ) :
    Puiseux (shift f k a) := hf.add ((Puiseux.power hk).mul_const a)

lemma shift_lt (f : ℝ → ℝ) (k : ℚ) (hab : a < b) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), shift f k a x < shift f k b x := by
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact add_lt_add_right (mul_lt_mul_of_pos_right hab (Real.rpow_pos_of_pos hx _)) _

lemma shift_between (f : ℝ → ℝ) (k : ℚ) (hab : a < b) {c : ℝ} (hc : c ∈ Icc a b) :
    Between (shift f k a) (shift f k b) (shift f k c) := by
  have hb := sub_pos.mpr hab
  refine ⟨(c-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr hc.1) hb.le,
    (div_le_iff₀ hb).mpr (by linarith [hc.2])⟩,?_⟩
  intro p
  unfold shift
  field_simp
  ring

theorem HasRate.interval (hh : A.HasRate f k) (ha : A.Valid X) (hf : Puiseux f)
    (hn : A.Neutral f) (ho : A.frame.Oriented X) (hX : X.drift 0 = 0)
    (hfail : ¬ X.PowerBall) (hk : 0 < k) :
    ∃ a b : ℝ, a ≤ 0 ∧ 0 ≤ b ∧ a < b ∧ ¬A.Lower (shift f k a) ∧ ¬A.Upper (shift f k b) := by
  by_cases hu : ∀ c : ℝ, 0 < c → A.Upper (fun p => f p+c*p^(k:ℝ))
  · by_cases hl : ∀ c : ℝ, 0 < c → A.Lower (fun p => f p-c*p^(k:ℝ))
    · obtain ⟨l,hl',hl⟩ := lower_higher ha hf hk hl
      obtain ⟨u,hu',hu⟩ := upper_higher ha hf hk hu
      obtain ⟨j,hj,hj'⟩ := exists_between (lt_min hl' hu')
      exfalso
      apply hh.no_close ha hf hn ho hX hfail (hk.trans hj) hj
        (hf.add (Puiseux.power (hk.trans hu'))) (hf.sub (Puiseux.power (hk.trans hl'))) hu hl
      · apply higher_contact (c := 1) (hj'.trans_le (min_le_right ..))
        filter_upwards [self_mem_nhdsWithin] with x hx
        rw [add_sub_cancel_left,abs_of_pos (Real.rpow_pos_of_pos hx _),one_mul]
      · apply higher_contact (c := 1) (hj'.trans_le (min_le_left ..))
        filter_upwards [self_mem_nhdsWithin] with x hx
        rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (Real.rpow_pos_of_pos hx _),one_mul]
    push Not at hl
    obtain ⟨c,hc,hl⟩ := hl
    exact ⟨-c,0,(neg_neg_of_pos hc).le,le_rfl,neg_neg_of_pos hc,
      by unfold shift; simpa only [neg_mul,sub_eq_add_neg] using hl,by simpa using hn.1⟩
  push Not at hu
  obtain ⟨c,hc,hu⟩ := hu
  exact ⟨0,c,le_rfl,hc.le,hc,by simpa using hn.2,hu⟩

end Study
end System
end STLC3
