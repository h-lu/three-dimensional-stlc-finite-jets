/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FiniteColumn
public import STLC3.SlotSmooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation SecondOrder Sheet

namespace Slot
variable {B : Slot} {u t : ℝ → ℝ} {W : Field} {s v : ℝ} {k : ℕ}

variable {κ : Type} {n : ℕ} {Y : κ → Field} {d : κ → ℝ → ℝ}
    {z : Domain} {a b f : Domain → ℝ}

open OnStrip

open IntervalChain
variable {a₀ τ₀ τ₁ t₀ v₀ C D L M : ℝ} {g : Domain → ℝ}

section
variable (B : Slot) (s a₀ : ℝ)

/-- Fraction and its inverse on a segment placed at absolute time a₀. -/
def fraction (x : ℝ) := (x-a₀)/B.span s
def instant (v : ℝ) := a₀ + B.span s*v
def pull (f : Domain → ℝ) (x : ℝ) := f (s,B.fraction s a₀ x)
def column (W : Field) (t : ℝ → ℝ) (j : ℕ) := B.pull s a₀ (B.Z W t j)

@[simp] lemma instant_zero : B.instant s a₀ 0 = a₀ := by simp [instant]
@[simp] lemma instant_one : B.instant s a₀ 1 = a₀+B.span s := by simp [instant]

lemma instant_mem (ht : 0 < B.span s) (hv : v ∈ Icc (0:ℝ) 1) :
    B.instant s a₀ v ∈ Icc a₀ (a₀+B.span s) :=
  ⟨le_add_of_nonneg_right (mul_nonneg ht.le hv.1),
    add_le_add_right (mul_le_of_le_one_right ht.le hv.2) _⟩

lemma fraction_mem (ht : 0 < B.span s) (hx : t₀ ∈ Icc a₀ (a₀+B.span s)) :
    B.fraction s a₀ t₀ ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr hx.1) ht.le,
    (div_le_one ht).mpr (by linarith [hx.2])⟩

lemma fraction_instant (ht : 0 < B.span s) (v : ℝ) :
    B.fraction s a₀ (B.instant s a₀ v) = v := by
  rw [fraction,instant,add_sub_cancel_left,mul_div_cancel_left₀ _ ht.ne']

lemma instant_fraction (ht : 0 < B.span s) (x : ℝ) :
    B.instant s a₀ (B.fraction s a₀ x) = x := by
  rw [instant,fraction,mul_div_cancel₀ _ ht.ne']
  ring

lemma pulled (ht : 0 < B.span s) (v : ℝ) (f : Domain → ℝ) :
    B.pull s a₀ f (B.instant s a₀ v) = f (s,v) := by rw [pull,B.fraction_instant s a₀ ht]

lemma pull_measurable (hf : Func f) : Measurable (B.pull s a₀ f) :=
  hf.measurable_on_curve ((Func.const s).prod
    ((Func.id.sub (Func.const a₀)).div (Func.const _)))

lemma fraction_analytic (x : ℝ) : AnalyticAt ℝ (B.fraction s a₀) x :=
  by
    change AnalyticAt ℝ (fun x => (x-a₀)/B.span s) _
    simp only [div_eq_mul_inv]
    exact (analyticAt_id.fun_sub analyticAt_const).fun_mul analyticAt_const

lemma pull_deriv (hd : DifferentiableAt ℝ (fun v => f (s,v)) (B.fraction s a₀ t₀)) :
    deriv (B.pull s a₀ f) t₀ = B.slope f (s,B.fraction s a₀ t₀) := by
  have he : HasDerivAt (B.fraction s a₀) (1/B.span s) t₀ :=
    ((hasDerivAt_id' t₀).sub_const a₀).div_const _
  simpa only [slope,mul_one_div,pull,Function.comp_def] using! (hd.hasDerivAt.comp t₀ he).deriv

lemma column_analytic (j : ℕ) (z : Domain) (hz : z = (s,B.fraction s a₀ t₀))
    (ha : B.At z) (hw : AnalyticAt ℝ (B.field W t s) ((B.body s).q z)) :
    AnalyticAt ℝ (B.column s a₀ W t j) t₀ := by
  subst z
  have hx := ad_analytic ha.basis.field hw (j+1)
  have hc := analytic_eval ha.basis.dual (hx.comp ha.basis.state)
  have hd : AnalyticAt ℝ (fun x => (s,B.fraction s a₀ x)) t₀ :=
    analyticAt_const.prod (B.fraction_analytic s a₀ t₀)
  exact (analyticAt_const (v := B.σ s^j)).fun_mul (hc.comp_of_eq hd rfl)

end
end Slot
end Transport
end STLC3
