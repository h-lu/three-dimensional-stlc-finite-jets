/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MovingChart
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

open SecondOrder

lemma fixed_differential (v : ℝ × Times n) {l : ℝ → ℝ}
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), f.covector s (fderiv ℝ f.surface (f.center s) v) = -l s)
    (hl : AnalyticAt ℝ l 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ h : f.moving.Regular i X (f.center s),
      (f.extended s h).differentiated (radial f.covector s) v = -radial l s := by
  filter_upwards [right_open he,f.dur_analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    f.covector_analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    hl.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with s hs hu hp ht h
  have ha : AnalyticAt ℝ f.surface (f.center s) := h.analytic
  have hd : HasDerivAt f.center (1,deriv f.dur s) s :=
    (hasDerivAt_id' s).prodMk hu.differentiableAt.hasDerivAt
  have hh := hessian_charge ha v hd hp.differentiableAt.hasDerivAt
    ht.differentiableAt.hasDerivAt hs
  have hw : (f.extended s h).whole = s • ((1:ℝ),deriv f.dur s) := by
    rw [f.extended_whole]
    simp [speed,radial]
  rw [Data.differentiated,add_apply,ContinuousLinearMap.flip_apply,hw,
    (f.extended s h).symm,map_smul,smul_apply,ContinuousLinearMap.comp_apply,
    radial,smul_apply,radial,← smul_add,← smul_neg]
  exact congrArg (fun t : ℝ => s • t) hh

lemma moving_slots : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ j, f.Live j →
    f.covector s (fderiv ℝ f.surface (f.center s) (0,unit j)) = -f.toll s j := by
  filter_upwards [f.moving_regular,(vertical f.theta).eventually f.local_conditions,
    self_mem_nhdsWithin,f.live_iff] with s hr hs hs' hp
  have hc := (hs hs').2.2.2.2.2.critical
  intro j hj
  have hh := hc.first (unit j) (unit_active ((hp j).mp hj))
  rw [gradient_at hc.time,unit_charge] at hh
  rw [show fderiv ℝ f.surface (f.center s) (0,unit j) = _ from f.extended_first s hr (unit j)]
  exact eq_neg_of_add_eq_zero_left hh

lemma speed_active : ∀ᶠ s in 𝓝[>] (0:ℝ), Active (f.dur s) (f.speed s) := by
  obtain ⟨_,_,hv⟩ := f.speed_bound
  filter_upwards [hv] with s hs j hj
  obtain ⟨_,_,h₁,h₂⟩ := hs j
  rw [hj,mul_zero] at h₂
  exact le_antisymm h₂ h₁

lemma speed_dead : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ j, ¬f.Live j → f.speed s j = 0 := by
  apply eventually_all.mpr
  intro j
  by_cases hj : f.Live j
  · exact Eventually.of_forall fun _ hn => (hn hj).elim
  exact (f.speed_active.and (f.dead_zero hj)).mono fun _ hh _ => hh.1 _ hh.2

variable {f}
lemma Realizes.stationary (h : f.Realizes P Q b c) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), f.covector s (fderiv ℝ f.surface (f.center s) (1,0)) = 0 := by
  filter_upwards [h.observe,f.moving_regular,right_open h.source] with s hs hr ht
  obtain ⟨o⟩ := hs
  exact o.start_stationary hr ht

/-- Stationarity and its derivative for a moving weighted source.
The radial derivative is s times ordinary differentiation. -/
theorem Realizes.charges (h : f.Realizes P Q b c) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ g : f.moving.Regular i X (f.center s),
      Charged (f.extended s g) f.Live (f.toll s) ((f.covector s).comp (f.extended s g).D) ∧
      Charged (f.extended s g) f.Live (f.rate s)
        ((f.extended s g).differentiated (radial f.covector s)) := by
  have hz := f.fixed_differential (1,0) (l := fun _ => 0)
    (by simpa using h.stationary) analyticAt_const
  have hd : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ j, f.Live j →
      ∀ g : f.moving.Regular i X (f.center s),
        (f.extended s g).differentiated (radial f.covector s) (0,unit j) = -f.rate s j := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : f.Live j
    · have h' := f.fixed_differential (0,unit j)
        (f.moving_slots.mono fun _ hh => hh j hj) (component f.toll_analytic j)
      filter_upwards [h',f.toll_analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds]
        with s hs ht _ g
      rw [rate,radial_component ht.differentiableAt]
      exact hs g
    exact Eventually.of_forall fun _ hn => (hj hn).elim
  filter_upwards [h.stationary,f.moving_slots,hz,hd,f.speed_dead] with s hs hv hz' hd' he g
  have h₀ : (f.extended s g).start = s • ((1:ℝ),(0:Times n)) := by
    change (s,(0:Times n)) = _
    simp
  refine ⟨⟨?_,he,hv⟩,⟨?_,he,fun j hj => hd' j hj g⟩⟩
  · rw [h₀,map_smul]
    exact (congrArg (s • ·) hs).trans (smul_zero s)
  rw [h₀,map_smul,hz' g]
  simp [radial]

end Hierarchy.Family
end STLC3
