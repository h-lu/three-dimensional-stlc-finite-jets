/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SupplyAppend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Traverse
variable {x y z f g k u : ℝ → ℝ} {a b t d r s v w l D C M : ℝ}

lemma right_pos (h : HasDerivAt x d t) (hd : 0 < d) :
    ∀ᶠ s in 𝓝[>] t, x t < x s := by
  have ht := h.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)
  filter_upwards [ht.eventually_const_lt hd,self_mem_nhdsWithin] with s hs hp
  rw [slope_def_field,lt_div_iff₀ (sub_pos.mpr hp),zero_mul] at hs
  exact sub_pos.mp hs

lemma left_pos (h : HasDerivAt x d t) (hd : 0 < d) :
    ∀ᶠ s in 𝓝[<] t, x s < x t := by
  have ht := h.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _)
  filter_upwards [ht.eventually_const_lt hd,self_mem_nhdsWithin] with s hs hp
  rw [slope_def_field,lt_div_iff_of_neg (sub_neg.mpr hp),zero_mul] at hs
  exact sub_neg.mp hs

lemma guard_right (h : HasDerivAt x d t) (hx : 0 ≤ x t) (hp : x t = 0 → 0 < d) :
    ∀ᶠ s in 𝓝[>] t, 0 < x s := by
  rcases hx.eq_or_lt with h₀|h₀
  · exact (right_pos h (hp h₀.symm)).mono fun _ hs => h₀.trans_lt hs
  exact (h.continuousAt.eventually_const_lt h₀).filter_mono nhdsWithin_le_nhds

lemma strict_end (h : HasDerivAt x d t) (hp : x t = 0 → 0 < d) (ht : 0 < t)
    (he : ∀ s ∈ Icc 0 t, 0 ≤ x s) : 0 < x t := by
  apply (he _ ⟨ht.le,le_rfl⟩).lt_of_ne
  intro hh
  obtain ⟨s,hs,hs'⟩ := ((left_pos h (hp hh.symm)).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT ht))).exists
  exact (he s (Ioo_subset_Icc_self hs')).not_gt (hs.trans_eq hh.symm)

/-- Continuous induction up to the first encounter with the terminal
level. A scalar clock growing at speed at least one bounds the duration. -/
lemma stop {P : ℝ → Prop} (hD : 0 < D) (hc : IsClosed ({s | P s} ∩ Icc 0 D))
    (hp : P 0) (hx : x 0 < b)
    (hmax : ∀ s ∈ Icc 0 D, P s → x s ≤ b)
    (he : ∀ s ∈ Ico 0 D, P s → x s < b → ∀ᶠ r in 𝓝[>] s, P r)
    (hF : ∀ s ∈ Icc 0 D, P s → x s < b →
      f s ∈ Ico 0 D ∧ ∃ d : ℝ, 1 ≤ d ∧ HasDerivAt f d s) :
    ∃ s ∈ Ioc 0 D, x s = b ∧ ∀ r ∈ Icc 0 s, P r := by
  by_contra hn
  have hg (s) (hs : s ∈ Icc 0 D) (hh : Icc 0 s ⊆ {s | P s}) : x s < b := by
    refine (hmax s hs (hh ⟨hs.1,le_rfl⟩)).lt_of_ne ?_
    intro h
    rcases hs.1.eq_or_lt with h₀|h₀
    · exact hx.ne ((congrArg x h₀).trans h)
    exact hn ⟨s,⟨h₀,hs.2⟩,h,fun _ hr => hh hr⟩
  have hh : Icc 0 D ⊆ {s | P s} :=
    hc.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hp
      (fun s hs h => he s hs (h ⟨hs.1,le_rfl⟩) (hg s (Ico_subset_Icc_self hs) h))
  have hl (s) (hs : s ∈ Icc 0 D) :=
    hF s hs (hh hs) (hg s hs ((Icc_subset_Icc_right hs.2).trans hh))
  have hd (s) (hs : s ∈ Icc 0 D) : DifferentiableAt ℝ f s ∧ 1 ≤ deriv f s := by
    obtain ⟨d,hd,hder⟩ := (hl s hs).2
    exact ⟨hder.differentiableAt,hder.deriv.symm ▸ hd⟩
  obtain ⟨r,hr,hr'⟩ := exists_deriv_eq_slope f hD
    (fun _ hs => (hd _ hs).1.continuousAt.continuousWithinAt)
    (fun _ hs => (hd _ (Ioo_subset_Icc_self hs)).1.differentiableWithinAt)
  have hu := (hd r (Ioo_subset_Icc_self hr)).2
  rw [hr',sub_zero,le_div_iff₀ hD] at hu
  linarith only [hu,(hl _ (left_mem_Icc.mpr hD.le)).1.1,(hl _ (right_mem_Icc.mpr hD.le)).1.2]

end Traverse
end STLC3
