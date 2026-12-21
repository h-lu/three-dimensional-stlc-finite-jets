/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Observed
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

/-- Initial position on the selected arc and independently variable
durations. The first coordinate is the arc parameter, not physical time. -/
def moving : Times.Chart n (ℝ × Times n) where
  point z := (z.2,f.start z.1)
  e j := (0,unit j)
  shift z r j := by simp

def center (s : ℝ) := (s,f.dur s)
def surface := f.moving.finish i X

lemma moving_stable (s : ℝ) (j : Fin n) :
    f.moving.Stable j (f.center s) (s,0) := by
  intro r
  simp [moving]

lemma moving_regular :
    ∀ᶠ s in 𝓝[>] (0:ℝ), f.moving.Regular i X (f.center s) := by
  have ht := (f.dur_analytic.prod f.start_analytic).continuousAt.tendsto
  rw [dur_zero,start_zero] at ht
  filter_upwards [(ht.eventually (Times.ready i X)).filter_mono nhdsWithin_le_nhds,
    f.start_analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with s hs ha
  exact ⟨(analytic_snd _).prod (ha.comp_of_eq (analytic_fst _) rfl),hs⟩

def extended (s : ℝ) (h : f.moving.Regular i X (f.center s)) :
    Hinge.Data (Fin n) (ℝ × Times n) :=
  h.data F (f.L s) (f.moving_stable s) (f.speed s)

lemma extended_whole (s : ℝ) (h : f.moving.Regular i X (f.center s)) :
    (f.extended s h).whole = (s,f.speed s) := by
  change (s,(0 : Times n)) + ∑ j, f.speed s j • ((0:ℝ),unit j) = _
  ext
  · simp [Prod.fst_sum]
  simp [Prod.snd_sum,Finset.sum_apply,unit_apply]

lemma extended_first (s : ℝ) (h : f.moving.Regular i X (f.center s)) (v : Times n) :
    (f.extended s h).D (0,v) = fderiv ℝ (endpoint i X (f.start s)) (f.dur s) v :=
  (slice_eq (show AnalyticAt ℝ f.surface (s,f.dur s) from h.analytic) v).symm

lemma extended_second (s : ℝ) (h : f.moving.Regular i X (f.center s)) (v w : Times n) :
    (f.extended s h).H (0,v) (0,w) =
      F.H (f.L s) (endpoint i X (f.start s)) (f.dur s) v w :=
  (slice_second (show AnalyticAt ℝ (fun z => f.covector s (f.surface z)) (s,f.dur s) from
    ((f.covector s).analyticAt _).comp h.analytic) v w).symm

variable {f}

lemma Observation.start_stationary (o : f.Observation P Q b c s)
    (h : f.moving.Regular i X (f.center s))
    (hs : ∀ᶠ r in 𝓝 s, ∃ w, (f.start r,w) ∈ P.S) :
    f.covector s (fderiv ℝ f.surface (f.center s) (1,0)) = 0 := by
  classical
  have hw := o.forward.optimal
  have ht := (along_tendsto s (1:ℝ)).eventually hs
  obtain ⟨U,hU,hg⟩ := ht.exists_mem
  choose! g hg' using hg
  let w := fun r : ℝ => if r = 0 then o.weight else g r
  let u := fun r : ℝ => (f.start (s+r • (1:ℝ)),w r)
  have hu : ∀ᶠ r in 𝓝 (0:ℝ), u r ∈ P.S := by
    filter_upwards [hU] with r hr
    by_cases hz : r = 0
    · simpa [u,w,hz] using (show (f.start s,o.weight) ∈ P.S from hw.source)
    simpa [u,w,hz] using hg' r hr
  have hd : HasDerivAt (fun r => (f.priced s).finish X (u r).1)
      (fderiv ℝ f.surface (f.center s) (1,0)) 0 := by
    have hh := along_deriv (show AnalyticAt ℝ f.surface (f.center s) from h.analytic)
      ((1:ℝ),(0:Times n))
    simpa [surface,center,moving,Times.Chart.finish,flow,priced,Times.finish,u] using hh
  have hh := hw.minimizes.stationarity (p := fun r => (f.priced s).record X (u r))
    o.derivative (by simp [u,w]) hd (hasDerivAt_const _ (f.priced s).cost)
    (hu.mono fun r hr => ⟨_,hr,_,hw.layout,hw.pos,hw.time,rfl⟩)
  rwa [mul_zero,add_zero] at hh

end Hierarchy.Family
end STLC3
