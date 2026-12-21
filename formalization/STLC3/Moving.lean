/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Failure
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m : ℕ} {X : System m} {D : PriceData X} {F : Frame} {b : ℝ≥0}
  {l : ℝ} {x : Plane} {o : Offer} {L : Plane →L[ℝ] ℝ}

/-- One-sided derivative test. There is no need to differentiate the norm
at the center of the plane penalty. -/
lemma right_min_deriv {f : ℝ → ℝ} {v : ℝ} (hd : HasDerivAt f v 0)
    (hm : ∀ᶠ t in 𝓝[>] (0:ℝ), f 0 ≤ f t) : 0 ≤ v := by
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [hm,self_mem_nhdsWithin] with t ht ht'
  rw [smul_eq_mul,zero_add]
  exact mul_nonneg (inv_pos.mpr (show 0 < t from ht')).le (sub_nonneg.mpr ht)

namespace PriceData

def moving (D : PriceData X) (F : Frame) (b : ℝ≥0) (l : ℝ) (h : Plane) (o : Offer) :=
  F.Z o.1.1 + b*‖h‖ + l * o.2.1 - D.value F b l (F.P o.1.1 + h)

lemma moving_nonneg (h : Plane) (ho : o ∈ D.candidates) :
    0 ≤ D.moving F b l h o := by
  apply sub_nonneg.mpr
  simpa only [Frame.objective,add_sub_cancel_left] using D.value_le F b l (F.P o.1.1+h) ho

namespace Minimizes
variable (ho : D.Minimizes F b l x o)

include ho in
lemma moving_zero : D.moving F b l (x - F.P o.1.1) o = 0 := by
  unfold moving
  rw [add_sub_cancel,← ho.2]
  exact sub_self _

variable {p : ℝ → Offer} {v : State} {c : ℝ}

lemma moving_deriv (hD : HasFDerivAt (D.value F b l) L x)
    (he : p 0 = o) (hp : HasDerivAt (fun t => (p t).1.1) v 0)
    (hc : HasDerivAt (fun t => (p t).2.1) c 0) :
    HasDerivAt (fun t => D.moving F b l (x - F.P o.1.1) (p t)) (F.normal L v + l*c) 0 := by
  have h₁ := (F.Z.hasFDerivAt.comp_hasDerivAt 0 hp).add_const (b * ‖x-F.P o.1.1‖)
  have h₂ := (F.P.hasFDerivAt.comp_hasDerivAt 0 hp).add_const (x-F.P o.1.1)
  have hh : HasFDerivAt (D.value F b l) L (F.P (p 0).1.1 + (x-F.P o.1.1)) := by
    rwa [he,add_sub_cancel]
  have h₃ := (h₁.add (hc.const_mul l)).sub (hh.comp_hasDerivAt 0 h₂)
  rw [show F.normal L v + l*c = F.Z v + l*c - L (F.P v) by
    simp only [Frame.normal,sub_apply,ContinuousLinearMap.comp_apply]
    ring]
  exact h₃

include ho

theorem stationarity (hD : HasFDerivAt (D.value F b l) L x)
    (he : p 0 = o) (hp : HasDerivAt (fun t => (p t).1.1) v 0)
    (hc : HasDerivAt (fun t => (p t).2.1) c 0)
    (valid : ∀ᶠ t in 𝓝 (0:ℝ), p t ∈ D.candidates) :
    F.normal L v + l*c = 0 := by
  have hm : IsLocalMin (fun t => D.moving F b l (x - F.P o.1.1) (p t)) 0 := by
    filter_upwards [valid] with t ht
    simp only [he,ho.moving_zero]
    exact moving_nonneg _ ht
  exact (moving_deriv hD he hp hc).deriv.symm.trans hm.deriv_eq_zero

theorem one_sided (hD : HasFDerivAt (D.value F b l) L x)
    (he : p 0 = o) (hp : HasDerivAt (fun t => (p t).1.1) v 0)
    (hc : HasDerivAt (fun t => (p t).2.1) c 0)
    (valid : ∀ᶠ t in 𝓝[>] (0:ℝ), p t ∈ D.candidates) :
    0 ≤ F.normal L v + l*c := by
  apply right_min_deriv (moving_deriv hD he hp hc)
  filter_upwards [valid] with t ht
  rw [he,ho.moving_zero]
  exact moving_nonneg _ ht

end Minimizes
end PriceData
end STLC3
