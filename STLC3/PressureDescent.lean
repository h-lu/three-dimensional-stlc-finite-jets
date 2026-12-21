/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AnalyticPressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Division
open Tame Tame.Radius Singular
variable {f g : Pair → ℝ} {C s r : ℝ} {k n : ℕ}

namespace Pressure

lemma step (h : Pressure f C) : ∃ g, Pressure g C ∧
    ∀ᶠ p in 𝓝 (0:Pair), f p = p.2 • g p := by
  obtain ⟨g,hg,_,he⟩ := last h.analytic h.axis
  refine ⟨g,⟨hg,?_,?_⟩,he⟩
  · have hh : AnalyticAt ℝ (fun r : ℝ => ((0:ℝ),r)) 0 := analyticAt_const.prod analyticAt_id
    apply analytic_identity (hg.comp (f := fun r => ((0:ℝ),r)) hh) analyticAt_const
      (U := Ioi (0:ℝ)) isOpen_Ioi (by rw [closure_Ioi]; exact le_rfl)
    filter_upwards [h.zero,hh.continuousAt.tendsto.eventually he] with r hz hr hp
    exact (smul_eq_zero.mp (hr.symm.trans hz)).resolve_left (show 0 < r from hp).ne'
  filter_upwards [h.signs,ArcFlow.at_axis he,ArcFlow.at_axis (dt_factor h.analytic hg he)]
    with s hs hh hd
  filter_upwards [hs,hh,hd,self_mem_nhdsWithin] with r hr hh hd hp
  change 0 < r at hp
  rw [hh,hd,smul_eq_mul,smul_eq_mul,mul_left_comm C] at hr
  exact ⟨nonpos_of_mul_nonpos_right hr.1 hp,lt_of_mul_lt_mul_left hr.2 hp.le⟩

lemma divides (h : Pressure f C) (n : ℕ) : ∃ g : Pair → ℝ, AnalyticAt ℝ g 0 ∧
    ∀ᶠ p in 𝓝 (0:Pair), f p = p.2^n • g p := by
  induction n generalizing f with
  | zero => exact ⟨f,h.analytic,by simp⟩
  | succ n ih =>
    obtain ⟨g,hg,he⟩ := h.step
    obtain ⟨u,hu,hu'⟩ := ih hg
    refine ⟨u,hu,?_⟩
    filter_upwards [he,hu'] with p hp hh
    rw [hp,hh,smul_smul,pow_succ']

lemma zero_row (h : Pressure f C) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝 (0:ℝ), f (s,r) = 0 := by
  obtain ⟨d,_,hh⟩ := AnalyticGerm.finite_order (p := (0:ℝ)) h.analytic
  obtain ⟨g,hg,he⟩ := h.divides d
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,ArcFlow.at_zero hg.eventually_analyticAt,
    ArcFlow.at_zero he.eventually_nhds] with s hs ha hh
  rcases hs with hs|⟨k,hk,v,hv,hl⟩
  · exact hs
  have hp : AnalyticAt ℝ (fun r : ℝ => (s,r)) 0 := analyticAt_const.prod analyticAt_id
  have hf : Leading d (fun r => f (s,r)) (g (s,0)) :=
    ⟨fun r => g (s,r),ha.comp (f := fun r => (s,r)) hp,rfl,hp.continuousAt.tendsto.eventually hh⟩
  exact (hv (hl.unique (hf.mono hk))).elim

theorem impossible (h : Pressure f C) : False := by
  have hw : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), dt f (s,r) = 0 := by
    have hu := analytic_identity h.analytic (analyticAt_const (v := (0:ℝ)))
      (U := {p : Pair | 0 < p.1}) (isOpen_lt continuous_const continuous_fst)
    have hz' : (0:Pair) ∈ closure {p : Pair | 0 < p.1} :=
      mem_closure_of_tendsto (show Tendsto (fun s => (s,(0:ℝ))) (𝓝[>] 0) (𝓝 0) from
        (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
          self_mem_nhdsWithin
    have h₀ : f =ᶠ[𝓝 0] (fun _ => 0) := by
      apply hu hz'
      obtain ⟨U,hU,hsub⟩ := Metric.eventually_nhds_iff_ball.mp h.analytic.eventually_analyticAt
      filter_upwards [ball_mem_nhds (0:Pair) hU,
        (continuousAt_fst (p := (0:Pair))).tendsto.eventually
          (eventually_nhdsWithin_iff.mp h.zero_row)] with p hp hh hm
      have hc : AnalyticOnNhd ℝ (fun r => f (p.1,r)) (ball (0:ℝ) U) := by
        intro r hr
        have h₁ : (p.1,r) ∈ ball (0:Pair) U := by
          simp only [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hp ⊢
          exact ⟨hp.1,by simpa only [mem_ball,dist_zero_right] using hr⟩
        exact (hsub _ h₁).comp (f := fun r => (p.1,r)) (analyticAt_const.prod analyticAt_id)
      have hk := hc.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const)
        (convex_ball _ _).isPreconnected (mem_ball_self hU) (hh hm)
      exact hk (show p.2 ∈ ball (0:ℝ) U by simp only [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hp ⊢; exact hp.2)
    apply ArcFlow.at_axis (P := fun p => dt f p = 0)
    filter_upwards [h₀.eventually_nhds] with p hp
    change f =ᶠ[𝓝 p] (fun _ => 0) at hp
    simp [dt,hp.fderiv_eq]
  obtain ⟨s,hs,hw,hz⟩ := (h.signs.and (hw.and h.zero_row)).exists
  obtain ⟨r,hr,he,hf⟩ := (hs.and (hw.and (hz.filter_mono nhdsWithin_le_nhds))).exists
  exact hr.2.not_ge (by rw [he,hf,mul_zero])

end Pressure

/-- A positive response at arbitrarily short *fixed* times. The threshold
in the second parameter can depend on that choice of time. -/
theorem fixed_time (ha : AnalyticAt ℝ f 0)
    (hz : ∀ᶠ r in 𝓝 (0:ℝ), f (0,r) = 0)
    (hd : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      f (s,r) ≤ 0 → C*f (s,r) < dt f (s,r)) :
    ∃ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < f (s,r) := by
  intro h
  apply Pressure.impossible (f := f) (C := C) ⟨ha,hz,?_⟩
  filter_upwards [h,hd,ArcFlow.at_zero ha.eventually_analyticAt] with s hs hh ha
  have ha' : AnalyticAt ℝ (fun r => f (s,r)) 0 :=
    ha.comp (f := fun r => (s,r)) (analyticAt_const.prod analyticAt_id)
  rcases one.dichotomy (from_analytic ha').known (one.const 0) with he|he
  · filter_upwards [hh,he] with r hr he
    exact ⟨he,hr he⟩
  exact (hs he).elim

end Division
end STLC3
