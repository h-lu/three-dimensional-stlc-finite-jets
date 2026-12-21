/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Primitive
public import STLC3.VisitCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


lemma nonneg_of_radial {g : ℝ → ℝ} (h : AnalyticAt ℝ g 0) (h₀ : g 0 = 0)
    (hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ radial g s) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ g s := by
  rw [eventually_nhdsWithin_iff] at hp
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff_ball.mp (hp.and h.eventually_analyticAt)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℝ) hδ),
    self_mem_nhdsWithin] with s hs hs'
  change 0 < s at hs'
  have hi : Icc 0 s ⊆ ball (0:ℝ) δ :=
    (convex_ball (0:ℝ) δ).ordConnected.out (mem_ball_self hδ) hs
  have hc : MonotoneOn g (Icc 0 s) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hb x (hi hx)).2.continuousAt.continuousWithinAt
    · exact fun x hx => (hb x (hi (interior_subset hx))).2.differentiableAt.differentiableWithinAt
    intro x hx
    rw [interior_Icc] at hx
    exact nonneg_of_mul_nonneg_right ((hb x (hi (Ioo_subset_Icc_self hx))).1 hx.1) hx.1
  exact h₀ ▸ hc (left_mem_Icc.mpr hs'.le) (right_mem_Icc.mpr hs'.le) hs'.le

namespace Times
variable {n : ℕ} {u v : ℝ → Times n}

lemma charge_analytic (hu : AnalyticAt ℝ u 0) (hv : AnalyticAt ℝ v 0) :
    AnalyticAt ℝ (fun s => charge (u s) (v s)) 0 :=
  Finset.analyticAt_fun_sum (f := fun j s => u s j * v s j) Finset.univ fun j _ =>
    (Hierarchy.component hu j).fun_mul (Hierarchy.component hv j)

lemma charge_radial (hu : AnalyticAt ℝ u 0) (hv : AnalyticAt ℝ v 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), radial (fun t => charge (u t) (v t)) s =
      charge (radial u s) (v s) + charge (u s) (radial v s) := by
  filter_upwards [hu.eventually_analyticAt,hv.eventually_analyticAt] with s hs ht
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun j t => u t j * v t j)
    (A' := fun j => deriv u s j * v s j + u s j * deriv v s j) (x := s)
    (fun j _ => (hasDerivAt_pi.mp hs.differentiableAt.hasDerivAt j).mul
      (hasDerivAt_pi.mp ht.differentiableAt.hasDerivAt j))
  simp only [radial,charge,hd.deriv,smul_eq_mul,Pi.smul_apply,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma charge_scale (u v : Times n) (s : ℝ) : charge u (s • v) = s * charge u v := by
  simp only [charge,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Times
end STLC3
