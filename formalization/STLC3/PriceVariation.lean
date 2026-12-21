/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FlexHessian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy

open Times Module

variable {B D n m : ℕ} {X : System m} {F : Frame} {i : Fin n → Label m}
    {ι : Type*} [Fintype ι] {j : ι ↪ Fin n} {r : ℝ → ℝ}
    {θ : Vary ι → Times n} {u : ℝ → Vary ι → Scales D}
    {q : ℝ → Vary ι → State} {g : ℝ → Vary ι → (Plane →L[ℝ] ℝ)}
    {t : ℝ → Vary ι → Times n}

theorem flex_lower [Nonempty ι] (hθ : AnalyticAt ℝ θ 0)
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < r s ∧ Isolated B j θ (u s 0) (r s) ∧ ∀ᶠ y in 𝓝 0,
      Critical F i X (u s y).1 (prices B (θ y) (u s y).2) (q s y) (g s y) (t s y))
    (hu : AnalyticAt ℝ (Function.uncurry u) 0)
    (hq : AnalyticAt ℝ (Function.uncurry q) 0)
    (hg : AnalyticAt ℝ (Function.uncurry g) 0)
    (ht : AnalyticAt ℝ (Function.uncurry t) 0)
    (hd : ∀ k, ∃ a, PowerUnit (a+1) (fun s y => t s y (j k))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∃ G : Submodule ℝ (Vary ι), Fintype.card ι ≤ finrank ℝ G + (D+8) ∧
        ∀ v, Active (t s 0) v → F.horizontalDeriv (endpoint i X (q s 0)) (t s 0) v = 0 →
          c * r s / longest j (t s 0) * ‖G.starProjection (Times.select j v)‖^2 ≤
            F.H (g s 0) (endpoint i X (q s 0)) (t s 0) v v := by
  obtain ⟨C,hC,hb⟩ := row_bound hd
  refine ⟨C⁻¹,by positivity,?_⟩
  filter_upwards [h,hb,diff_slice hu,diff_slice hq,diff_slice hg,diff_slice ht]
    with s hs hx h₀ h₁ h₂ h₃
  obtain ⟨G,hG,he⟩ := flex_point hs.2.2 hθ hs.2.1 h₀.hasFDerivAt h₁.hasFDerivAt
    h₂.hasFDerivAt h₃.hasFDerivAt hs.1 (mul_pos hC hx.1) (hx.2 h₃)
  refine ⟨G,hG,?_⟩
  intro v hv hy
  apply (mul_le_mul_iff_right₀ (mul_pos hC hx.1)).mp
  refine le_trans (le_of_eq ?_) (he v hv hy)
  have hp := hx.1
  field_simp

namespace Family
variable {K : ℝ} {Q : Set State} (f : Family B D F i X Q K)

def vary (j : ι ↪ Fin n) (y : Vary ι) : Times n :=
  fun r => f.theta r + adjust j 0 1 y r / f.coeff r

@[simp] lemma vary_zero (j : ι ↪ Fin n) : f.vary j 0 = f.theta := by
  ext r
  simp [vary]

lemma analytic_vary (j : ι ↪ Fin n) : AnalyticAt ℝ (f.vary j) 0 :=
  AnalyticAt.pi (fun k => analyticAt_const.fun_add
    ((component (analytic_adjust j 0 1 0) k).div analyticAt_const (f.coeff_pos k).ne'))

lemma bill_eq (z : Times n × ℝ) (p v : Times n) :
    f.basicPrice z * charge (prices B p (f.layer z)) v =
      charge (fun k => f.basicPrice z * prices B p (f.layer z) k) v := by
  simp only [charge,Finset.mul_sum,mul_assoc]

lemma isolated (j : ι ↪ Fin n) {s : ℝ}
    (hl : Layers f.depth f.frozen (f.layer (f.theta,s)) (s^f.exponent)) {a : ℝ}
    (ha : ∀ k, f.scale (f.theta,s) (j k) = a) :
    Isolated B j (f.vary j) (f.basicPrice (f.theta,s),f.layer (f.theta,s)) a := by
  let z := (f.theta,s)
  intro y v
  have he : (fun k => f.basicPrice z * prices B (f.vary j y) (f.layer z) k) =
      adjust j (f.actual z) a y := by
    funext k
    by_cases hk : k ∈ Set.range j
    · obtain ⟨r,rfl⟩ := hk
      rw [adjust_selected,prices,vary,adjust_selected,← ha r]
      change f.basicPrice z * ((f.theta (j r) + ((0:Times n) (j r) + 1*y r) /
        f.coeff (j r)) * weight B (f.layer z) (j r)) =
          f.basicPrice z * (f.theta (j r) * weight B (f.layer z) (j r)) +
            f.scale z (j r) * y r
      rw [show weight B (f.layer z) (j r) = _ from hl.factor B (j r),scale]
      change _ * ((_ + _ / f.coeff (j r)) * (_ * f.coeff (j r))) =
        _ * (_ * (_ * f.coeff (j r))) + _ * _ * _
      have hc := (f.coeff_pos (j r)).ne'
      simp only [Pi.zero_apply,zero_add,one_mul]
      field_simp
      ring
    rw [adjust_other _ _ _ _ hk,actual,factors,prices,prices,vary,adjust_other _ _ _ _ hk]
    simp [z]
  dsimp only [billing]
  rw [vary_zero,bill_eq,bill_eq,he,adjust_charge]
  rfl

end Family
end Hierarchy
end STLC3
