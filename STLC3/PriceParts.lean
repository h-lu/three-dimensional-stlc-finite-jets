/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LayerNode
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy
open Times Positions Param

variable {B D n m : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {Q : Set State} {d : Fin D} {h : Times D}
    {s : ℝ} {y : Fin D → ℕ}

def moving (B : ℕ) (d : Fin D) (h : Times D) (r : Fin n) :=
  ∏ k, if d ≤ k then h k ^ power B r k else 1

def fixed (B : ℕ) (d : Fin D) (y : Fin D → ℕ) (r : Fin n) :=
  ∏ k, if k < d then reciprocal y k ^ power B r k else 1

lemma moving_pos (hh : Valid h) (B : ℕ) (d : Fin D) (r : Fin n) :
    0 < moving B d h r := by
  apply Finset.prod_pos
  intro k _
  split
  · exact pow_pos (hh k).1 _
  · exact one_pos

lemma fixed_pos (B : ℕ) (d : Fin D) (y : Fin D → ℕ) (r : Fin n) :
    0 < fixed B d y r := by
  apply Finset.prod_pos
  intro k _
  split
  · exact pow_pos (valid_reciprocal y k).1 _
  · exact one_pos

lemma Layers.factor (hl : Layers d y h s) (B : ℕ) (r : Fin n) :
    weight B h r = moving B d h r * fixed B d y r := by
  rw [moving,fixed,← Finset.prod_mul_distrib,weight]
  apply Finset.prod_congr rfl
  intro k _
  by_cases hk : k < d
  · simp [hk,not_le.mpr hk,hl.2.2.1 k hk]
  simp [hk,le_of_not_gt hk]

namespace Family

variable (f : Family B D F i X Q K)
def coeff (r : Fin n) := fixed B f.depth f.frozen r
def scale (z : Times n × ℝ) (r : Fin n) :=
  f.basicPrice z * moving B f.depth (f.layer z) r

lemma coeff_pos (r : Fin n) : 0 < f.coeff r := fixed_pos _ _ _ _

lemma scale_pos : ∀ᶠ z in 𝓝 (f.theta,(0:ℝ)), 0 < z.2 → ∀ r, 0 < f.scale z r := by
  filter_upwards [f.local_conditions] with z hz hs r
  exact mul_pos (hz hs).2.2.2.2.2.price.1 (moving_pos (hz hs).1.1 _ _ _)

lemma actual_eq : ∀ᶠ z in 𝓝 (f.theta,(0:ℝ)), 0 < z.2 →
    ∀ r, f.actual z r = f.scale z r * (f.coeff r * z.1 r) := by
  filter_upwards [f.local_conditions] with z hz hs r
  rw [actual,factors,prices,scale,coeff,(hz hs).1.factor]
  ring

lemma scale_analytic (r : Fin n) : AnalyticAt ℝ (fun z => f.scale z r) (f.theta,0) := by
  refine f.germ.price.fun_mul (Finset.analyticAt_fun_prod _ fun k _ => ?_)
  by_cases hk : f.depth ≤ k
  · simp only [hk,ite_true]
    exact (component f.germ.layers k).fun_pow _
  simp only [hk,ite_false]
  exact analyticAt_const

lemma scale_zero (r : Fin n) : f.scale (f.theta,0) r = 0 := by
  simp [scale,basicPrice,f.germ.price_zero]

end Family
end Hierarchy
end STLC3
