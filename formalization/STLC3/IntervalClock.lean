/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Estimates
public import STLC3.ChainSigns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {a b B A C δ ε : ℝ} {α f g R : ℝ → ℝ} {d : ℕ}


def clock (a b : ℝ) (α : ℝ → ℝ) (x : Icc a b) := ∫ r in a..x.val, α r

def restrict (a b : ℝ) (f : ℝ → ℝ) (x : Icc a b) := f x.val

lemma part {x y : Icc a b} (h : x ≤ y) :
    uIcc x.val y.val ⊆ uIcc a b := by
  rw [uIcc_of_le (show x.val ≤ y.val from h)]
  exact (Icc_subset_Icc x.property.1 y.property.2).trans Icc_subset_uIcc

lemma clock_diff (hα : IntervalIntegrable α volume a b) (x y : Icc a b) (h : x ≤ y) :
    clock a b α y - clock a b α x = ∫ r in x.val..y.val, α r := by
  have hs : uIcc a x.val ⊆ uIcc a b := by
    rw [uIcc_of_le x.property.1]
    exact (Icc_subset_Icc le_rfl x.property.2).trans Icc_subset_uIcc
  rw [sub_eq_iff_eq_add',clock,clock]
  exact (intervalIntegral.integral_add_adjacent_intervals (hα.mono_set hs)
    (hα.mono_set (part h))).symm

lemma clock_mono (hα : IntervalIntegrable α volume a b)
    (hp : 0 ≤ᵐ[volume.restrict (Icc a b)] α) :
    Monotone (clock a b α) := by
  intro x y h
  rw [← sub_nonneg,clock_diff hα _ _ h]
  exact intervalIntegral.integral_nonneg_of_ae_restrict h
    (ae_mono (Measure.restrict_mono (Icc_subset_Icc x.property.1 y.property.2) le_rfl) hp)

lemma normal_clock (hab : a ≤ b) (hα : IntervalIntegrable α volume a b)
    (hp : 0 ≤ᵐ[volume.restrict (Icc a b)] α)
    (he : A = ∫ r in a..b, α r) (ha : 0 < A) :
    Normal (fun x => clock a b α x / A) := by
  let u : Icc a b := ⟨a,left_mem_Icc.mpr hab⟩
  let v : Icc a b := ⟨b,right_mem_Icc.mpr hab⟩
  have hu : clock a b α u / A = 0 := by simp [clock,u]
  have hv : clock a b α v / A = 1 := by
    rw [show clock a b α v = A from he.symm,div_self ha.ne']
  have hm : Monotone (fun x => clock a b α x / A) :=
    fun x y h => div_le_div_of_nonneg_right (clock_mono hα hp h) ha.le
  refine ⟨hm,fun x => ⟨hu.ge.trans (hm (show u ≤ x from x.property.1)),
    (hm (show x ≤ v from x.property.2)).trans hv.le⟩,?_⟩
  have hc := (hα.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
  rw [uIcc_of_le hab] at hc
  have hh := intermediate_value_Icc hab (hc.div_const A)
  intro r hr
  obtain ⟨x,hx,hx'⟩ := hh (show r ∈ Icc (clock a b α u/A) (clock a b α v/A) by
    rwa [hu,hv])
  exact ⟨⟨x,hx⟩,hx'⟩


lemma Link.of_ae (hα : IntervalIntegrable α volume a b)
    (hp : 0 ≤ᵐ[volume.restrict (Icc a b)] α)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hr : IntervalIntegrable R volume a b)
    (he : ∀ᵐ x ∂volume.restrict (Icc a b), |deriv f x - α x * g x| ≤ R x)
    (hb : (∫ r in a..b, R r) ≤ B) :
    Link (clock a b α) (restrict a b f) (restrict a b g) B := by
  have hr₀ : 0 ≤ᵐ[volume.restrict (Ioc a b)] R :=
    ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      (he.mono fun _ h => (abs_nonneg _).trans h)
  have h (x y : Icc a b) (hxy : x ≤ y) (L : ℝ) :
      ((∀ z ∈ Icc x y, L ≤ restrict a b g z) →
        (clock a b α y-clock a b α x)*L-B ≤ restrict a b f y-restrict a b f x) ∧
      ((∀ z ∈ Icc x y, restrict a b g z ≤ L) →
        restrict a b f y-restrict a b f x ≤ (clock a b α y-clock a b α x)*L+B) := by
    have hs : Icc x.val y.val ⊆ Icc a b := Icc_subset_Icc x.property.1 y.property.2
    have hxy' : x.val ≤ y.val := hxy
    have hj := (hf.mono (part hxy))
    have hi := (hα.mono_set (part hxy)).mul_const L
    have hk := hr.mono_set (part hxy)
    have hu := (intervalIntegral.integral_mono_interval x.property.1 hxy' y.property.2 hr₀ hr).trans hb
    have hg := ae_mono (Measure.restrict_mono hs le_rfl) (hp.and he)
    rw [clock_diff hα x y hxy]
    simp only [restrict]
    constructor
    · intro hL
      have hm := intervalIntegral.integral_mono_ae_restrict hxy' (hi.sub hk)
        hj.intervalIntegrable_deriv (by
          filter_upwards [hg,ae_restrict_mem measurableSet_Icc] with z hz hz'
          have hh : L ≤ g z := hL ⟨z,hs hz'⟩ hz'
          linarith [mul_le_mul_of_nonneg_left hh hz.1,(abs_le.mp hz.2).1])
      rw [hj.integral_deriv_eq_sub,intervalIntegral.integral_sub hi hk,
        intervalIntegral.integral_mul_const] at hm
      linarith
    intro hL
    have hm := intervalIntegral.integral_mono_ae_restrict hxy' hj.intervalIntegrable_deriv
      (hi.add hk) (by
        filter_upwards [hg,ae_restrict_mem measurableSet_Icc] with z hz hz'
        have hh : g z ≤ L := hL ⟨z,hs hz'⟩ hz'
        linarith [mul_le_mul_of_nonneg_left hh hz.1,(abs_le.mp hz.2).2])
    rw [hj.integral_deriv_eq_sub,intervalIntegral.integral_add hi hk,
      intervalIntegral.integral_mul_const] at hm
    linarith
  exact ⟨fun _ _ e _ => (h _ _ e _).1,fun _ _ e _ => (h _ _ e _).2⟩

end IntervalChain
end STLC3
