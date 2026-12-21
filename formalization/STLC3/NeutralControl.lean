/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ShiftGain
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

/-- Uniform conclusion for a single coefficient in the interval case
of the ray proposition. -/
def Controlled (A : Study) (f : ℝ → ℝ) (k : ℚ) (η C : ℝ) :=
  ∀ p ∈ Ico 0 η, ∀ q ∈ Ico 0 η, ∀ t ∈ Ico 0 η, 0 < A.gainAt f t p q →
    0 < p ∧ 0 < q ∧ |p-q| ≤ C*t*max p q ∧ A.gainAt f t p q ≤ C*t*(max p q)^(k:ℝ)

theorem HasRate.control (hh : A.HasRate f k) (ha : A.Valid X) (hf : Puiseux f)
    (ho : A.frame.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬ X.PowerBall) (hk : 0 < k)
    (ha₀ : a ≤ 0) (hb₀ : 0 ≤ b) (hab : a < b)
    (hl : ¬A.Lower (shift f k a)) (hu : ¬A.Upper (shift f k b)) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ c ∈ Icc a b, A.Controlled (shift f k c) k η C := by
  have hfa := shift_puiseux hf hk a
  have hfb := shift_puiseux hf hk b
  have hs := interval_slow ha hfa hfb ho hX hfail (shift_lt f k hab) hu hl
  obtain ⟨R,C,B,r,h⟩ := ha.range
  obtain ⟨ε,hε,hs,⟨_,K,_,hK,hr⟩,h₁,h₂⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT h.radius)).and
      (hs.and (hh.and ((small_height hfa h.radius).and (small_height hfb h.radius))))).exists
  obtain ⟨M,hM,hpwr⟩ := power_diff hk hε.1
  obtain ⟨δ,hδ,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hr
  let H := b-a
  let D := K+(M+2*A.slopeCost C)*H
  let L := max ε⁻¹ D
  let η := min δ (ε/3)
  have hη : η ≤ ε/3 := min_le_right ..
  have hη' : η ≤ ε := by linarith [hε.1]
  have hη'' := hη'.trans hε.2.le
  have h₀ := hε.1
  refine ⟨η,L,lt_min hδ (by positivity),lt_max_of_lt_left (inv_pos.mpr h₀),?_⟩
  intro c hc p hp q hq t ht hg
  have hbet := shift_between f k hab hc
  obtain ⟨ht₀,hp₀,hq₀,hd,hl,hu⟩ := hs _ hbet p ⟨hp.1,hp.2.trans_le hη'⟩
    q ⟨hq.1,hq.2.trans_le hη'⟩ t ⟨ht.1,ht.2.trans_le hη⟩ hg
  refine ⟨hp₀,hq₀,?_,?_⟩
  · have hm := mul_le_mul_of_nonneg_right (show ε⁻¹ ≤ L from le_max_left ..)
      (mul_nonneg ht.1 (hp₀.le.trans (le_max_left p q)))
    rw [← mul_assoc L] at hm
    exact ((le_inv_mul_iff₀ h₀).mpr hd).trans hm
  have hheight {x : ℝ} (hx : x ∈ Ico 0 η) (c : ℝ) (hc : c ∈ Icc a b) :
      |shift f k c x| ≤ r :=
    (shift_between f k hab hc).bound (h₁ x ⟨hx.1,hx.2.le.trans hη'⟩)
      (h₂ x ⟨hx.1,hx.2.le.trans hη'⟩)
  have hf' {x : ℝ} (hx : x ∈ Ico 0 η) : |f x| ≤ r := by
    simpa using hheight hx 0 ⟨ha₀,hb₀⟩
  have hc' : |c| ≤ H := abs_le.mpr (by unfold H; constructor <;> linarith [hc.1,hc.2])
  have hchg := h.shift_gain hk ⟨ht.1,ht.2.le.trans hη''⟩ ⟨hp.1,hp.2.le.trans hη''⟩
    ⟨hq.1,hq.2.le.trans hη''⟩ (hf' hp) (hf' hq) (hheight hp c hc) (hheight hq c hc) hc'
    (hpwr _ _ _ hp₀ hq₀ hd)
  obtain ⟨hb,_,hb'⟩ := he ⟨hp₀,hp.2.trans_le (min_le_left _ _)⟩
  have hu' := rate_apply ⟨ht₀,ht.2.le.trans hη'⟩ hl hu hb
  have hl' := Real.rpow_le_rpow hp.1 (le_max_left p q)
    (by exact_mod_cast hk.le : (0:ℝ) ≤ k)
  have hcap := hu'.trans (mul_le_mul_of_nonneg_right
    (hb'.trans (mul_le_mul_of_nonneg_left hl' hK.le)) ht.1)
  have hL := mul_le_mul_of_nonneg_right (show D ≤ L from le_max_right ..)
    (mul_nonneg ht.1 (Real.rpow_nonneg (hp.1.trans (le_max_left p q)) (k:ℝ)))
  unfold D at hL
  linarith only [hL,hcap,hchg]

end Study
end System
end STLC3
