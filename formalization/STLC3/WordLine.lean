/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Radial
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param

variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X : System m}
    {Q : Set State} {K : ℝ} (f : Family B D F i X Q K)

def dur (s : ℝ) := f.times (f.theta,s)
def toll (s : ℝ) : Times n := f.actual (f.theta,s)
def L (s : ℝ) := f.normal (f.theta,s)
def covector (s : ℝ) := F.normal (f.L s)
def speed := radial f.dur
def rate := radial f.toll
def endState (s : ℝ) := endpoint i X 0 (f.dur s)

lemma dur_analytic : AnalyticAt ℝ f.dur 0 :=
  f.germ.duration.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

lemma dur_zero : f.dur 0 = 0 := f.germ.duration_zero

lemma toll_analytic : AnalyticAt ℝ f.toll 0 := by
  have h : AnalyticAt ℝ f.factors (f.theta,0) :=
    price_analytic (analytic_fst _) f.germ.layers B
  have ht : AnalyticAt ℝ f.actual (f.theta,0) :=
    AnalyticAt.pi (fun j => f.germ.price.fun_mul (component h j))
  exact ht.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

lemma toll_zero : f.toll 0 = 0 := by
  ext
  simp [toll,actual,basicPrice,f.germ.price_zero]

lemma L_analytic : AnalyticAt ℝ f.L 0 :=
  f.germ.normal.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

lemma covector_analytic : AnalyticAt ℝ f.covector 0 := by
  let R := (ContinuousLinearMap.compL ℝ State Plane ℝ).flip F.P
  exact analyticAt_const.fun_sub ((R.analyticAt _).comp f.L_analytic)

lemma end_analytic : AnalyticAt ℝ f.endState 0 :=
  (flow_analytic i X).comp_of_eq (f.dur_analytic.prod analyticAt_const)
    (Prod.ext f.dur_zero rfl)

lemma end_zero : f.endState 0 = 0 := by
  rw [endState,dur_zero]
  exact flow_zero _ _

lemma ready : ∀ᶠ s in 𝓝[>] (0:ℝ), Ready i X (f.dur s,0) := by
  have ht := f.dur_analytic.continuousAt.tendsto
  rw [dur_zero] at ht
  exact ((ht.prodMk_nhds tendsto_const_nhds).eventually (Times.ready i X)).filter_mono
    nhdsWithin_le_nhds

lemma live_pos {j : Fin n} (h : f.Live j) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < f.dur s j := by
  filter_upwards [(vertical f.theta).eventually (PositiveOrder.pos h),self_mem_nhdsWithin]
    with s hs hs'
  exact hs hs'

lemma dead_zero {j : Fin n} (h : ¬ f.Live j) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), f.dur s j = 0 :=
  (vertical f.theta).eventually ((f.orders j).resolve_right h)

lemma live_iff : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ j, f.Live j ↔ 0 < f.dur s j := by
  apply eventually_all.mpr
  intro j
  by_cases h : f.Live j
  · exact (f.live_pos h).mono fun _ hs => iff_of_true h hs
  exact (f.dead_zero h).mono fun _ hs => iff_of_false h (by simp [hs])

lemma toll_pos :
    ∀ᶠ s in 𝓝[>] (0:ℝ), (∀ j, 0 < f.toll s j) ∧ Monotone (f.toll s) := by
  filter_upwards [(vertical f.theta).eventually f.local_conditions,self_mem_nhdsWithin]
    with s hs hs'
  have h := hs hs'
  have hl := h.2.2.2.2.2.price.1
  have hp := h.2.1
  refine ⟨fun j => mul_pos hl (hp.1 j),?_⟩
  intro j k hj
  rcases hj.eq_or_lt with rfl|hj
  · exact le_rfl
  exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left (hp.1 j).le f.lower).trans
    (hp.2 j k hj).le) hl.le

lemma speed_bound :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∀ j, 0 ≤ f.dur s j ∧ f.dur s j ≤ 2 * f.speed s j ∧ 0 ≤ f.speed s j ∧
        f.speed s j ≤ C * f.dur s j := by
  apply radial_bounds_all f.dur_analytic f.dur_zero
  intro j
  by_cases h : f.Live j
  · exact Or.inr (f.live_pos h)
  exact Or.inl (f.dead_zero h)

lemma rate_bound :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∀ j, 0 ≤ f.toll s j ∧ f.toll s j ≤ 2 * f.rate s j ∧ 0 ≤ f.rate s j ∧
        f.rate s j ≤ C * f.toll s j :=
  radial_bounds_all f.toll_analytic f.toll_zero (fun j =>
    Or.inr (f.toll_pos.mono (fun _ h => h.1 j)))

end Hierarchy.Family
end STLC3
