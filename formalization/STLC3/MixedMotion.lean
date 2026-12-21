/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TransportCommuting
public import STLC3.StripDual
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open SecondOrder
abbrev Domain := ℝ × ℝ

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {q r : Domain → G} {z : Domain} {c w : ℝ} {τ : ℝ → ℝ}


def delta (q : Domain → G) (w : ℝ) (z : Domain) := fderiv ℝ q z (w,0)

def axisTime (z : Domain) (τ : ℝ → ℝ) (t : ℝ) :=
  z + t • ((0,(τ z.1)⁻¹):Domain)

def axisParam (z : Domain) (w t : ℝ) := z + t • ((w,0):Domain)

def logRate (τ : ℝ → ℝ) (z : Domain) (w : ℝ) := w*deriv τ z.1 / τ z.1

@[simp] lemma time_zero (z : Domain) (τ : ℝ → ℝ) : axisTime z τ 0 = z := by simp [axisTime]
@[simp] lemma param_zero (z : Domain) (w : ℝ) : axisParam z w 0 = z := by simp [axisParam]

lemma param_rate (hq : AnalyticAt ℝ q z) (w : ℝ) :
    HasDerivAt (fun t => q (axisParam z w t)) (delta q w z) 0 :=
  along_deriv hq _

lemma time_rate (hq : AnalyticAt ℝ q z)
    (he : fderiv ℝ q z (0,1) = τ z.1 • r z) (ht : τ z.1 ≠ 0) :
    HasDerivAt (fun t => q (axisTime z τ t)) (r z) 0 := by
  have hd := along_deriv hq ((0,(τ z.1)⁻¹):Domain)
  rw [show ((0,(τ z.1)⁻¹):Domain) = (τ z.1)⁻¹ • ((0,1):Domain) by ext <;> simp,
    map_smul,he,inv_smul_smul₀ ht] at hd
  simpa [axisTime,Prod.smul_mk] using hd

lemma mixed [CompleteSpace G] {v : G} (hq : AnalyticAt ℝ q z)
    (he : ∀ᶠ y in 𝓝 z, fderiv ℝ q y (0,1) = τ y.1 • r y)
    (ht : τ z.1 ≠ 0) (ha : AnalyticAt ℝ τ z.1)
    (hr : HasDerivAt (fun t => r (axisParam z w t)) v 0) :
    HasDerivAt (fun t => delta q w (axisTime z τ t)) (v + logRate τ z w • r z) 0 := by
  have hh := along_deriv hq.fderiv ((w,0):Domain)
  have hx := hh.clm_apply (hasDerivAt_const (0:ℝ) ((0,1):Domain))
  have hτ : HasDerivAt (fun t => τ (axisParam z w t).1) (w*deriv τ z.1) 0 := by
    have h₀ : HasDerivAt (fun t => (axisParam z w t).1) w 0 :=
      (along z ((w,0):Domain) 0).fst
    have hd := (show HasDerivAt τ _ (axisParam z w 0).1 by
      rw [param_zero]; exact ha.differentiableAt.hasDerivAt).comp 0 h₀
    rw [mul_comm] at hd
    exact hd
  have hu : fderiv ℝ (fderiv ℝ q) z (w,0) (0,1) =
      τ z.1 • v + (w*deriv τ z.1) • r z := by
    have hd := hτ.smul hr
    rw [param_zero] at hd
    simp only [map_zero,add_zero] at hx
    exact hx.unique (hd.congr_of_eventuallyEq ((along_tendsto z _).eventually he))
  have hv := (along_deriv hq.fderiv ((0,(τ z.1)⁻¹):Domain)).clm_apply
    (hasDerivAt_const 0 ((w,0):Domain))
  convert! hv using 1
  rw [map_zero,add_zero,((hq.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)).eq (0,(τ z.1)⁻¹) (w,0),
    show ((0,(τ z.1)⁻¹):Domain) = (τ z.1)⁻¹ • ((0,1):Domain) by ext <;> simp,
    map_smul,hu,smul_add,inv_smul_smul₀ ht,smul_smul,logRate,div_eq_inv_mul]

end Transport
end STLC3
