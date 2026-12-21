/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WordLine
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge

variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X : System m}
    {K : ℝ} (f : Family B D F i X {0} K)

lemma initial : ∀ᶠ s in 𝓝[>] (0:ℝ), f.source (f.theta,s) = 0 :=
  f.germ.line.mono fun _ h => h.2.1

lemma stationary :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ j, f.Live j →
      f.covector s (fderiv ℝ (endpoint i X 0) (f.dur s) (unit j)) = -f.toll s j := by
  filter_upwards [(vertical f.theta).eventually f.local_conditions,self_mem_nhdsWithin,
    f.initial,f.live_iff] with s hs hs' he hp
  have hc := (hs hs').2.2.2.2.2.critical
  rw [he] at hc
  intro j hj
  have hh := hc.first (unit j) (unit_active ((hp j).mp hj))
  rw [gradient_at hc.time,unit_charge] at hh
  exact eq_neg_of_add_eq_zero_left hh

lemma stationary_deriv :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ j, f.Live j →
      F.H (f.L s) (endpoint i X 0) (f.dur s) (unit j) (f.speed s) +
        radial f.covector s (fderiv ℝ (endpoint i X 0) (f.dur s) (unit j)) =
          -f.rate s j := by
  filter_upwards [right_open f.stationary, f.ready,
    f.dur_analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    f.covector_analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    f.toll_analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds]
    with s hs hr hu hp hl
  intro j hj
  have ha : AnalyticAt ℝ (endpoint i X 0) (f.dur s) := hr.fixed.analytic
  have hh := hessian_charge ha (unit j) hu.differentiableAt.hasDerivAt
    hp.differentiableAt.hasDerivAt (component hl j).differentiableAt.hasDerivAt
      (hs.mono fun _ h => h j hj)
  rw [F.H_symm _ ha,rate,radial_component hl.differentiableAt,speed,radial,map_smul,
    smul_apply,radial,smul_apply,radial,← smul_add,
    ← smul_neg]
  exact congrArg (fun t : ℝ => s • t) hh

def hinge (s : ℝ) (h : Ready i X (f.dur s,0)) := h.data F (f.L s) (f.speed s)

theorem charges :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ h : Ready i X (f.dur s,0),
      Charged (f.hinge s h) f.Live (f.toll s) ((f.covector s).comp (f.hinge s h).D) ∧
      Charged (f.hinge s h) f.Live (f.rate s) ((f.hinge s h).differentiated (radial f.covector s)) := by
  obtain ⟨_,_,hv⟩ := f.speed_bound
  have hd : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ j, ¬f.Live j → f.dur s j = 0 := by
    apply eventually_all.mpr
    intro j
    by_cases hj : f.Live j
    · exact Eventually.of_forall fun _ hn => (hn hj).elim
    exact (f.dead_zero hj).mono fun _ hh _ => hh
  filter_upwards [f.stationary,f.stationary_deriv,hv,hd] with s hs hs' hu hz
  intro h
  have hh (j) (hj : ¬f.Live j) : (f.hinge s h).speed j = 0 := by
    change f.speed s j = 0
    obtain ⟨_,_,h₁,h₂⟩ := hu j
    rw [hz _ hj,mul_zero] at h₂
    exact le_antisymm h₂ h₁
  refine ⟨⟨map_zero _,hh,hs⟩,⟨map_zero _,hh,?_⟩⟩
  intro j hj
  have he : (f.hinge s h).whole = f.speed s := h.whole _ _ _
  simp only [Data.differentiated,add_apply,ContinuousLinearMap.flip_apply,he]
  exact hs' j hj

end Hierarchy.Family
end STLC3
