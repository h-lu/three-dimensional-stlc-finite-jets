/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MarginShift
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

lemma Upper.at_fixed (hu : A.Upper f) (h : A.Range X R C b r)
    (hf : Puiseux f) (hε : ε ∈ Ioc 0 r) :
    ∀ᶠ q in 𝓝[>] (0:ℝ), ∃ d ∈ Ioc (0:ℝ) 1, 0 < A.outward f ε q d := by
  obtain ⟨u,hs,he⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hε.1)).and
    (hu.all_radii h.toValid hf)).exists
  filter_upwards [he,small_height hf h.radius,Ioo_mem_nhdsGT h.radius] with q he hh hq
  obtain ⟨d,hd,hg⟩ := he
  have hp := inner_mem hq.1 (show d ∈ Icc (0:ℝ) 1 from ⟨hd.1.le,hd.2⟩)
  have ht := (mul_le_of_le_one_right hε.1.le hd.2).trans hε.2
  have hm := h.mono ⟨mul_nonneg hε.1.le hd.1.le,ht⟩
    ⟨mul_nonneg hs.1.le hd.1.le,mul_le_mul_of_nonneg_right hs.2.le hd.1.le⟩
    ⟨hp.1,hp.2.trans hq.2.le⟩ ⟨hq.1.le,hq.2.le⟩
    (hh _ hp) (hh _ (right_mem_Icc.mpr hq.1.le))
  exact ⟨d,hd,hg.trans_le hm⟩

/-- A perturbation above the margin order cannot exit the upper class. -/
theorem MarginOrder.persist (hm : A.MarginOrder f k) (ha : A.Valid X) (hf : Puiseux f)
    (hj : 0 < j) (hkj : k < j) (hv : 0 ≤ v) : A.Upper (shift f j (-v)) := by
  obtain ⟨_,K,_,_,hs⟩ := ha.shift_loss hf hj
  apply Eventually.frequently
  filter_upwards [hm,hs,self_mem_nhdsWithin] with ε hm hs hε
  obtain ⟨c,_,hc,_,hm⟩ := hm
  obtain ⟨q,hq,hm,hs,hq'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hε)).and
    (hm.and ((hs v hv).and (power_lt (by exact_mod_cast hkj : (k:ℝ) < j) (K*v/c))))).exists
  rw [div_mul_eq_mul_div,div_lt_iff₀ hc] at hq'
  obtain ⟨d,hd,hd'⟩ := margin_test hm.2.1 (mul_nonneg hc.le (Real.rpow_nonneg hq.1.le _))
  refine ⟨q,hq,d,hd,?_⟩
  linarith only [hd',(hs _ hd).2,mul_lt_mul_of_pos_right hq' hd.1]

/-- The margin order can be reached with a finite coefficient.
The proof keeps one budget fixed when choosing this coefficient. -/
theorem MarginOrder.exit (hm : A.MarginOrder f k) (ha : A.Valid X) (hf : Puiseux f)
    (hk : 0 < k) : ∃ v : ℝ, 0 < v ∧ ¬A.Upper (shift f k (-v)) := by
  obtain ⟨R,C,b,r,h⟩ := ha.range
  obtain ⟨c,_,hc,_,hs⟩ := ha.shift_loss hf hk
  obtain ⟨ε,hε,⟨_,K,_,hK,hm⟩,hs⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT h.radius)).and
    (hm.and hs)).exists
  refine ⟨K/c,div_pos hK hc,?_⟩
  intro hu
  obtain ⟨q,⟨d,hd,hg⟩,hm,hs⟩ := ((hu.at_fixed h (shift_puiseux hf hk _)
    ⟨hε.1,hε.2.le⟩).and (hm.and (hs (K/c) (div_pos hK hc).le))).exists
  have hh := (hs _ hd).1
  rw [mul_div_cancel₀ _ hc.ne'] at hh
  have hb := (margin_apply hd hm.1).trans (mul_le_mul_of_nonneg_right hm.2.2 hd.1.le)
  linarith only [hg,hh,hb]

end Study
end System
end STLC3
