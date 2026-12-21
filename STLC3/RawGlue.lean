/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RawChain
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

lemma subset_interval (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    uIcc x y ⊆ uIcc a b := by
  rw [uIcc_of_le hxy,uIcc_of_le (hax.trans (hxy.trans hyb))]
  exact Icc_subset_Icc hax hyb

lemma join_ac (hab : a ≤ b) (hbc : b ≤ c)
    (hl : AbsolutelyContinuousOnInterval f a b)
    (hr : AbsolutelyContinuousOnInterval f b c) :
    AbsolutelyContinuousOnInterval f a c := by
  have hi := hl.intervalIntegrable_deriv.trans hr.intervalIntegrable_deriv
  have hd := hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => f a) a c :=
    (contDiff_const (n := 1) (𝕜 := ℝ)).contDiffOn.absolutelyContinuousOnInterval
  apply (hc.add hd).congr
  rw [uIcc_of_le (hab.trans hbc)]
  intro x hx
  change f a + (∫ t in a..x, deriv f t) = f x
  rcases le_total x b with h|h
  · rw [(hl.mono (subset_interval le_rfl hx.1 h)).integral_deriv_eq_sub]
    ring
  have ht := hr.mono (subset_interval le_rfl h hx.2)
  rw [← intervalIntegral.integral_add_adjacent_intervals hl.intervalIntegrable_deriv
    ht.intervalIntegrable_deriv,hl.integral_deriv_eq_sub,ht.integral_deriv_eq_sub]
  ring

lemma join_ae {P : ℝ → Prop}
    (hl : ∀ᵐ t ∂volume.restrict (Icc a b), P t)
    (hr : ∀ᵐ t ∂volume.restrict (Icc b c), P t) :
    ∀ᵐ t ∂volume.restrict (Icc a c), P t := by
  rw [ae_restrict_iff' measurableSet_Icc] at *
  filter_upwards [hl,hr] with t ht hu h
  exact (le_total t b).elim (fun he => ht ⟨h.1,he⟩) (fun he => hu ⟨he,h.2⟩)

namespace Raw
variable (h : Raw Z d α f C e a b)
include h

lemma sub (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    Raw Z d α f C e x y := by
  have hi := subset_interval hax hxy hyb
  have hs := Icc_subset_Icc hax hyb
  exact ⟨hxy,h.pos,h.nn,h.alpha.mono_set hi,ae_restrict_of_ae_restrict_of_subset hs h.an,
    h.bound.mono (image_mono hs),fun j hj => (h.regular j hj).mono hi,h.stop,
    fun j hj => ae_restrict_of_ae_restrict_of_subset hs (h.rate j hj)⟩

lemma join (k : Raw Z d α f C e b c) : Raw Z d α f C e a c := by
  refine ⟨h.le.trans k.le,h.pos,h.nn,h.alpha.trans k.alpha,join_ae h.an k.an,?_,
    fun j hj => join_ac h.le k.le (h.regular j hj) (k.regular j hj),h.stop,
    fun j hj => join_ae (h.rate j hj) (k.rate j hj)⟩
  refine (h.bound.union k.bound).mono ?_
  rintro _ ⟨t,ht,rfl⟩
  rcases le_total t b with he|he
  · exact Or.inl ⟨t,⟨ht.1,he⟩,rfl⟩
  exact Or.inr ⟨t,⟨he,ht.2⟩,rfl⟩

lemma raise (hc : C ≤ D) : Raw Z d α f D e a b := by
  refine ⟨h.le,h.pos.trans hc,h.nn,h.alpha,h.an,h.bound,h.regular,h.stop,fun j hj => ?_⟩
  filter_upwards [h.an,h.rate j hj] with t ht he
  obtain ⟨r,hr,hm⟩ := he
  refine ⟨r,hr,fun L hl => (hm L hl).trans (mul_le_mul_of_nonneg_right hc ?_)⟩
  exact add_nonneg (add_nonneg ((abs_nonneg _).trans (hl j le_rfl))
    (mul_nonneg ht (abs_nonneg _))) h.nn

end Raw
end IntervalChain
end STLC3
