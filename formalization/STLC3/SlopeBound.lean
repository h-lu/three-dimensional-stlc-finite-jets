/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BandSupport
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

lemma band_fixed_time {P : BandPoint → Prop} (h : ∀ᶠ z in H.band, P z) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ z in H.band, P ((t,z.1.2),z.2) := by
  obtain ⟨n,hn⟩ := h
  filter_upwards [eventually_curry_iff.mp hn] with t ht
  exact ⟨n,eventually_curry_iff.mpr (Eventually.of_forall fun _ => ht)⟩

lemma strip_width (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided) (n : ℕ)
    (hk : 0 ≤ K) :
    ∀ᶠ i in atTop, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z ∈ H.strip i r, ∀ w ∈ H.strip i r,
      K*|z-w| ≤ r^n := by
  filter_upwards [(H.grows ha hc).eventually (eventually_gt_atTop (n:ℝ))] with i hi
  have hj : (n:ℝ) < H.mid i := hi.trans (by exact_mod_cast H.lt_mid i)
  filter_upwards [power_lt hj (K*2)] with r hr z hz w hw
  have hd := (abs_sub_le z (H.P (i+1) r) w).trans (add_le_add (mem_strip.mp hz)
    ((abs_sub_comm ..).le.trans (mem_strip.mp hw)))
  rw [Real.rpow_natCast] at hr
  linarith only [mul_le_mul_of_nonneg_left hd hk,hr]

/-- The Lipschitz estimate in height on a single closed strip. The
diameter is smaller than the variation radius throughout the strip. -/
theorem Variations.lip (h : H.Variations M) (ha : A.Valid X) (hc : A.Divided)
    (hm : Rel M.upto) (ht : 0 < t) (hs : ∀ᶠ p in H.band, A.Safe M t p.1.2 p.2) :
    ∃ l C, 0 ≤ C ∧ H.SlopeBound (A.slope M t) l C := by
  obtain ⟨K,hK,n,hn⟩ := h.radius ha hc hm ht
  obtain ⟨l,he,hl,hk⟩ := ((band_high (hn.and hs)).and
    ((H.strip_width ha hc n (show 0 ≤ K+4 by positivity)).and
      (H.strip_width ha hc 1 hK.le))).exists
  obtain ⟨_,hh⟩ := (eventually_curry_iff.mp he).exists
  refine ⟨l,K*(1+(K+4)^2),by positivity,?_⟩
  filter_upwards [hh,hl,hk,self_mem_nhdsWithin] with r hh hl hk hr u hu v hv
  obtain ⟨⟨a,δ,hd,h₁⟩,hs⟩ := hh u hu
  obtain ⟨⟨b,γ,hg,h₂⟩,hs'⟩ := hh v hv
  rw [← h₁.eq_slope hr hs le_rfl,← h₂.eq_slope hr hs' le_rfl]
  by_cases he : u = v
  · subst v
    rw [h₁.unique h₂ hr hs,sub_self,sub_self,abs_zero,mul_zero,mul_zero]
  have hd' : 0 < |u-v| := abs_pos.mpr (sub_ne_zero.mpr he)
  have hl' := hl u hu v hv
  apply h₁.compare h₂ hr hs hd' le_rfl (by simpa using hk u hu v hv)
  · exact (le_mul_of_one_le_left hd'.le (show 1 ≤ K+4 by linarith)).trans
      (hl'.trans hd.le)
  exact hl'.trans hg.le


end ContactSequence

end Study
end System
end STLC3
