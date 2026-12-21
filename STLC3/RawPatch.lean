/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RawGlue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {a b c x y C D e : ℝ} {α β f g : ℝ → ℝ} {d : ℕ} {Z Y : ℕ → ℝ → ℝ}

lemma interior_ae (a b : ℝ) : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact ae_restrict_mem measurableSet_Ioo

lemma same_interior (he : EqOn f g (Ioo a b)) :
    f =ᵐ[volume.restrict (Icc a b)] g :=
  (interior_ae a b).mono fun _ ht => he ht

lemma patch_integrable (hab : a ≤ b) (h : IntervalIntegrable f volume a b)
    (he : EqOn f g (Ioo a b)) : IntervalIntegrable g volume a b := by
  apply h.congr_ae
  rw [uIoc_of_le hab,restrict_Ioc_eq_restrict_Icc]
  exact same_interior he

lemma patch_bound (h : BddAbove ((fun t => |f t|) '' Icc a b))
    (he : EqOn f g (Ioo a b)) : BddAbove ((fun t => |g t|) '' Icc a b) := by
  obtain ⟨M,hM⟩ := h
  refine ⟨max M (max |g a| |g b|),?_⟩
  rintro _ ⟨t,ht,rfl⟩
  rcases ht.1.eq_or_lt with rfl|ha
  · exact le_max_of_le_right (le_max_left _ _)
  rcases ht.2.eq_or_lt with rfl|hb
  · exact le_max_of_le_right (le_max_right _ _)
  change |g t| ≤ _
  rw [← he (show t ∈ Ioo a b from ⟨ha,hb⟩)]
  exact le_max_of_le_left (hM (mem_image_of_mem _ ht))

namespace Raw
variable (h : Raw Z d α f C e a b)
include h

/-- The chain is glued at the endpoints. The speed and the forcing
need only agree in the open intervals. -/
lemma patch (hz : ∀ j, EqOn (Z j) (Y j) (Icc a b)) (hy : Y d = 0)
    (ha : EqOn α β (Ioo a b)) (hf : EqOn f g (Ioo a b)) :
    Raw Y d β g C e a b := by
  refine ⟨h.le,h.pos,h.nn,patch_integrable h.le h.alpha ha,?_,patch_bound h.bound hf,?_,hy,?_⟩
  · filter_upwards [h.an,same_interior ha] with t ht he
    exact ht.trans_eq he
  · intro j hj
    apply (h.regular j hj).congr
    rw [uIcc_of_le h.le]
    exact hz j
  intro j hj
  filter_upwards [h.rate j hj,interior_ae a b] with t ht he
  obtain ⟨v,hv,hm⟩ := ht
  have hh : Y j =ᶠ[𝓝 t] Z j :=
    Eventually.mono (show ∀ᶠ x in 𝓝 t, x ∈ Ioo a b from isOpen_Ioo.mem_nhds he)
      fun _ hx => (hz j (Ioo_subset_Icc_self hx)).symm
  refine ⟨v,hv.congr_of_eventuallyEq hh,fun L hL => ?_⟩
  have hi := Ioo_subset_Icc_self he
  rw [← ha he,← hf he,← hz _ hi]
  exact hm L fun i hi' => by rw [hz i hi]; exact hL i hi'

end Raw
end IntervalChain
end STLC3
