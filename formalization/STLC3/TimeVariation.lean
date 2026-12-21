/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TimeCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open SecondOrder

namespace Times

variable {m n : ℕ} {X : System m} {D : PriceData X} {F : Frame} {b : ℝ≥0}
    {l : ℝ} {x : Plane} {L : Plane →L[ℝ] ℝ} {s : State × ℝ}
    {i : Fin n → Label m} {ρ t v : Times n}

/-- Two-sided admissible variations keep every empty slot fixed. -/
def Active (t v : Times n) := ∀ j, t j = 0 → v j = 0

def charge (ρ v : Times n) := ∑ j, ρ j * v j

lemma affine_cost (i : Fin n → Label m) (ρ t v : Times n) (r : ℝ) :
    (plan i ρ (t + r • v)).cost = (plan i ρ t).cost + r*charge ρ v := by
  rw [cost,cost,charge,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change ρ j * (t j+r*v j) = ρ j*t j + r*(ρ j*v j)
  ring

lemma feasible (h : D.Optimal F b l x s (plan i ρ t)) (ht : (plan i ρ t).time < D.T)
    (hv : Active t v) :
    ∀ᶠ r in 𝓝 (0:ℝ), (plan i ρ (t + r • v)).Positive ∧ (plan i ρ (t + r • v)).time ≤ D.T := by
  have hp := positive.mp h.pos
  have h₁ : ∀ᶠ r in 𝓝 (0:ℝ), ∀ j, 0 ≤ (t+r • v) j := by
    refine eventually_all.mpr fun j => ?_
    by_cases hz : t j = 0
    · exact Eventually.of_forall (fun _ => by simp [hz,hv j hz])
    exact (show ContinuousAt (fun r : ℝ => (t+r • v) j) 0 by fun_prop).tendsto.eventually_const_le
      (by simpa using (hp j).lt_of_ne (Ne.symm hz))
  rw [time] at ht
  have h₂ := (show ContinuousAt (fun r : ℝ => ∑ j, (t + r • v) j) 0 by
    fun_prop).tendsto.eventually_le_const (show (∑ j, (t+(0:ℝ) • v) j) < D.T by simpa using ht)
  filter_upwards [h₁,h₂] with r hr hr'
  exact ⟨positive.mpr hr,by rwa [time]⟩

lemma offer (h : D.Optimal F b l x s (plan i ρ t))
    {t' : Times n} {s' : State × ℝ} (hs : s' ∈ D.S)
    (hp : (plan i ρ t').Positive ∧ (plan i ρ t').time ≤ D.T) :
    (plan i ρ t').record X s' ∈ D.candidates :=
  ⟨s',hs,plan i ρ t',(layout.trans layout.symm).trans h.layout,hp.1,hp.2,rfl⟩

variable (h : D.Optimal F b l x s (plan i ρ t)) (ht : (plan i ρ t).time < D.T)
    (hd : HasFDerivAt (D.value F b l) L x)

include h ht hd in
theorem stationary (hv : Active t v) :
    F.normal L (fderiv ℝ (endpoint i X s.1) t v) + l*charge ρ v = 0 := by
  let o := fun r : ℝ => (plan i ρ (t+r • v)).record X s
  refine h.minimizes.stationarity hd (p := o) (by simp [o]) ?_ ?_ ?_
  · simpa only [o,Plan.record,finish] using along_deriv (analytic_time h.fits) v
  · have hc := ((hasDerivAt_id' (0:ℝ)).mul_const (charge ρ v)).const_add (plan i ρ t).cost
    simpa only [o,Plan.record,affine_cost,one_mul] using hc
  · exact (feasible h ht hv).mono (fun _ hr => offer h h.source hr)

include h ht hd in
theorem kernel (hv : Active t v) (hk : F.horizontalDeriv (endpoint i X s.1) t v = 0) :
    0 ≤ F.H L (endpoint i X s.1) t v v := by
  apply h.minimizes.kernel hd (analytic_time h.fits) finish.symm hk (c := charge ρ v)
  filter_upwards [feasible h ht hv] with r hr
  exact ⟨_,offer h h.source hr,finish,affine_cost i ρ t v r⟩

include h ht hd in
/-- The initial point is allowed to move analytically along a fixed
source. Its auxiliary weight is not differentiated. -/
theorem kernel_extended {α : ℝ} {q : ℝ → State} (hq : AnalyticAt ℝ q 0) (hq₀ : q 0 = s.1)
    (hs : ∀ᶠ r in 𝓝 (0:ℝ), ∃ z, (q r,z) ∈ D.S)
    (hv : Active t v)
    (hk : F.horizontalDeriv (fun z : ℝ × Times n => endpoint i X (q z.1) z.2)
      (0,t) (α,v) = 0) :
    0 ≤ F.H L (fun z : ℝ × Times n => endpoint i X (q z.1) z.2) (0,t) (α,v) (α,v) := by
  let Φ := fun z : ℝ × Times n => endpoint i X (q z.1) z.2
  have hΦ : AnalyticAt ℝ Φ (0,t) := by
    refine analytic (s := Prod.snd) (ρ := ρ) (B := D.B) (δ := D.δ)
      (q := fun z : ℝ × Times n => q z.1) (hq.comp (f := Prod.fst) (analytic_fst _))
      (fun j => ((ContinuousLinearMap.proj j : Times n →L[ℝ] ℝ).analyticAt _).comp
        (f := Prod.snd) (analytic_snd _)) ?_
    simpa only [hq₀] using h.fits
  have he : Φ (0,t) = ((plan i ρ t).record X s).1.1 := by
    simp [Φ,hq₀,Plan.record,finish]
  have hα : Tendsto (fun r : ℝ => r*α) (𝓝 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun r : ℝ => r*α) 0 by fun_prop).tendsto
  apply h.minimizes.kernel hd hΦ he hk (c := charge ρ v)
  filter_upwards [feasible h ht hv,hα.eventually hs] with r hr hz
  obtain ⟨w,hw⟩ := hz
  refine ⟨_,offer h hw hr,?_,affine_cost i ρ t v r⟩
  simp [Plan.record,finish,Φ]

end Times
end STLC3
