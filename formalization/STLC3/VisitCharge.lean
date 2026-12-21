/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VisitCovector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K)

variable {f}

lemma Realizes.differential (hr : f.Realizes P Q b c) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (r : ℝ) (v : Times n), Active (f.dur s) v →
      f.covector s (fderiv ℝ f.surface (f.center s) (r,v)) = -charge (f.toll s) v := by
  filter_upwards [hr.stationary,f.moving_regular,(vertical f.theta).eventually f.local_conditions,
    self_mem_nhdsWithin] with s hz ha hs hs' r v hv
  have hc := (hs hs').2.2.2.2.2.critical
  have hh := hc.first v hv
  rw [gradient_at hc.time] at hh
  have hv' : f.covector s (fderiv ℝ f.surface (f.center s) (0,v)) = -charge (f.toll s) v := by
    rw [show fderiv ℝ f.surface (f.center s) (0,v) = _ from f.extended_first s ha v]
    simp only [charge,Finset.mul_sum,← mul_assoc] at hh
    exact eq_neg_of_add_eq_zero_left hh
  rw [show (r,v) = r • ((1:ℝ),(0 : Times n)) + (0,v) by simp,
    map_add,map_smul,map_add,map_smul,hz,smul_zero,zero_add,hv']

namespace Visit
variable (w : f.Visit)

def tolls (s : ℝ) := f.toll (w.base s)
def gamma (s : ℝ) := charge (w.tolls s) (w.pre s)
def B₀ (s : ℝ) := charge (w.tolls s) (radial w.pre s)

lemma tolls_analytic : AnalyticAt ℝ w.tolls 0 :=
  f.toll_analytic.comp_of_eq w.analytic w.zero

lemma tolls_zero : w.tolls 0 = 0 := by rw [tolls,w.zero,f.toll_zero]

lemma tolls_positive : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ j, 0 < w.tolls s j :=
  (w.right.eventually f.toll_pos).mono fun _ h => h.1

lemma gamma_cost : ∀ᶠ s in 𝓝[>] (0:ℝ), w.gamma s = f.price (w.base s) * (w.up s).cost := by
  filter_upwards [w.right.eventually f.price_times] with s hs
  simp only [gamma,tolls,charge,up,Times.cost,Finset.mul_sum,← mul_assoc,hs]

lemma gamma_bounds (h : f.Realizes P Q b c) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ w.gamma s ∧
      w.gamma s < f.price (w.base s) * f.tolerance (w.base s) := by
  filter_upwards [w.tolls_positive,w.chosen,w.right.eventually h.small,
    w.right.eventually f.price_times] with s hp hc hs hl
  unfold gamma charge tolls
  refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hp j).le (hc.1 j),?_⟩
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left hs.2.2.1 hs.1)
  simp only [priced,Times.cost,Finset.mul_sum,← mul_assoc,hl]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc.2.1 j) (hp j).le

/-- Formula (pre). The differentiation on the right acts only on spent
times, even though the starting point and the prices also vary. -/
theorem pairing (h : f.Realizes P Q b c) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), w.p s (radial w.q s) = -w.B₀ s := by
  filter_upwards [w.transport,w.right.eventually h.differential,w.active] with s he hd ha
  exact he.trans (hd _ _ ha)

end Visit
end Hierarchy.Family
end STLC3
