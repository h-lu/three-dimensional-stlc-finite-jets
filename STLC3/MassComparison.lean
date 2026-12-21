/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VerticalMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion.Remove

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v q p a b : ℝ → E} {e : E} {t d m c δ η C r w : ℝ} {k K : ℝ → ℝ}


lemma Mass.compare (h : Mass k K m)
    (h₀ : q 0 = 0) (hq : ∀ t ∈ UnitTime, HasDerivWithinAt q (u t) UnitTime t)
    (hd : ∀ t ∈ UnitTime, ‖u t‖ ≤ η*k t+C) :
    ∀ t ∈ UnitTime, ‖q t‖ ≤ η*K t+C*t := by
  let B := fun t => η*K t+C*t
  have he (t : ℝ) (ht : t ∈ UnitTime) : HasDerivAt B (η*k t+C) t := by
    have hs : HasDerivAt (fun y => C*y) C t := by simpa using (hasDerivAt_id' t).const_mul C
    exact ((h.derivative _ ht).const_mul η).add hs
  intro t ht
  apply image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (a := 0) (b := 1) (f := q) (f' := u) (B := B) (B' := fun t => η*k t+C)
    _ _ _ _ _ _ ht
  · exact fun t ht => (hq t ht).continuousWithinAt
  · exact fun t ht => (hq t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
  · simp [B,h₀,h.zero]
  · exact fun t ht => (he t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (he t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  exact fun t ht => hd t (Ico_subset_Icc_self ht)

theorem Mass.control (h : Mass k K m) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hs : δ ≤ 1/2)
    (hc : 0 ≤ c) (h₀ : q 0 = 0) (hq : ∀ t ∈ UnitTime, HasDerivWithinAt q (u t) UnitTime t)
    (hd : ∀ t ∈ UnitTime, ‖u t‖ ≤ η*k t+δ*(‖q t‖+c*K t)) :
    ∀ t ∈ UnitTime, ‖q t‖ ≤ 2*(η+δ*c)*K 1 := by
  have hq' : ContinuousOn q UnitTime := fun t ht => (hq t ht).continuousWithinAt
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hq'.norm
  have hb := h.compare (η := η) (C := δ*(‖q t‖+c*K 1)) h₀ hq (by
    intro s hs
    exact (hd s hs).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (hm hs) (mul_le_mul_of_nonneg_left (h.upper _ hs) hc)) hδ))) t ht
  have h₁ := h.positive 1 (right_mem_Icc.mpr zero_le_one)
  have h₂ := hb.trans (add_le_add (mul_le_mul_of_nonneg_left (h.upper _ ht) hη)
    (mul_le_of_le_one_right (by positivity) ht.2))
  intro s hs'
  apply (show ‖q s‖ ≤ ‖q t‖ from hm hs').trans
  linarith only [h₂,mul_le_mul_of_nonneg_right hs (norm_nonneg (q t))]

end Motion.Remove
end STLC3
