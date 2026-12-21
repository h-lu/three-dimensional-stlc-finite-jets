/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ActualCost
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

variable {f} {M N R : System.Move} {α : ℝ} {G : Stage F X Y α M N n n}

namespace Visit
variable (w : f.Visit) {d μ : ℝ} {k : ℕ}
open System.Cut

open ArcFlow
variable {a : ℝ → ℝ} {v : Input m} {V : Field} {e : ℕ} {u : State}

open Turn
variable {j : Label m} {C : ℝ}

variable {t : ℝ → ℝ} {H : Stage F X X.opposite α M N n n}

variable {π : State → Plane} {J : ℝ → Projector}

lemma jac_limit (hπ : AnalyticAt ℝ π 0) (hz : fderiv ℝ π 0 (F.point 0 1) = 0) :
    Tendsto (fun s => jac (Turn.restrict F (w.normal s) (fderiv ℝ π (w.q s))))
      (𝓝[>] 0) (𝓝 (Turn.area F (fderiv ℝ π 0))) := by
  have hj := (jac_cont.comp (restrict_cont F)).continuousAt.tendsto.comp
    ((w.normal_analytic.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).prodMk_nhds
      (hπ.fderiv.continuousAt.tendsto.comp w.q_limit))
  simpa only [Function.comp_apply,restrict_eq hz,Turn.area] using! hj

variable {w}
lemma Negative.true_error (hn : w.Negative V) (A : RadialArc w.plane)
    (h : f.Realizes G.left G.right b c) (hb : 0 < b) (ha : α ≤ 2*b)
    (hv : AnalyticAt ℝ V 0) (hc : w.Crossing V C)
    (hπ : AnalyticAt ℝ π 0) (hz : fderiv ℝ π 0 (F.point 0 1) = 0) (hd : 0 < d) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), overhead F (w.normal s) (fderiv ℝ π (w.q s)) *
      Turn.cost F (w.normal s) (radial w.q s) (V (w.q s)) ≤ d * |w.cross V s| := by
  obtain ⟨r,hr⟩ := w.vanishing_overhead A h hb ha hπ hz
  obtain ⟨g,hg,he⟩ := hn.true_cost h hv
  have ht := (hg.const_mul |r|).mul_const C
  rw [mul_zero,zero_mul] at ht
  filter_upwards [hr,he,hc,ht.eventually_le_const hd] with s hr' he' hc' ht'
  have hm : 0 ≤ Turn.cost F (w.normal s) (radial w.q s) (V (w.q s)) := by
    unfold Turn.cost; positivity
  have hh := hr'.trans (mul_le_mul_of_nonneg_right (le_abs_self r) (norm_nonneg _))
  refine (mul_le_mul hh he' hm (by positivity)).trans ?_
  rw [mul_mul_mul_comm]
  by_cases hp' : 0 ≤ |r| * g s
  · exact (mul_le_mul_of_nonneg_left hc'.2.le hp').trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ht' (abs_nonneg _))
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp') (by positivity)).trans
    (mul_nonneg hd.le (abs_nonneg _))

/-- The true arc need not be tangent to the normal. Vanishing of the
vertical derivative at zero pays for this difference at every order. -/
theorem Negative.project_true (hn : w.Negative V) (A : RadialArc w.plane)
    (h : f.Realizes G.left G.right b c) (hb : 0 < b) (ha : α ≤ 2*b)
    (hv : AnalyticAt ℝ V 0) (hc : w.Crossing V C)
    (hπ : AnalyticAt ℝ π 0) (hz : fderiv ℝ π 0 (F.point 0 1) = 0)
    (hj : Turn.area F (fderiv ℝ π 0) ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Orients (Turn.area F (fderiv ℝ π 0)) (w.cross V s)
      (Turn.projected π w.q V s) := by
  have hd : 0 < |Turn.area F (fderiv ℝ π 0)| / 4 := by positivity
  have ht := ((w.jac_limit hπ hz).sub_const (Turn.area F (fderiv ℝ π 0))).abs
  rw [sub_self,abs_zero] at ht
  filter_upwards [hc.nonzero,hn.true_error A h hb ha hv hc hπ hz hd,w.normal_unit,w.projected,
    (chain hπ w.q_analytic w.q_zero).filter_mono nhdsWithin_le_nhds,
    ht.eventually_le_const hd] with s hs hm hu hq he hj'
  rw [Turn.projected,he,cross,hq.1]
  refine project_bound hu hj ?_ ?_ hj'
  · rw [← hq.1]; exact hs.1
  rw [← hq.1]; exact hm

end Visit
end Hierarchy.Family
end STLC3
