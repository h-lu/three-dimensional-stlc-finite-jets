/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MotionEquation
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion

variable {ι : Type*} [Fintype ι] {m : ℕ} {v : ι → Input m}
    {a : Coeff ι} {X : System m}

lemma continuous_rhs {q : PathSpace} (v : ι → Input m) (a : Coeff ι)
    (hb : ‖q‖ ≤ X.region.r) : Continuous (rhs v X a q) := by
  have hc := Average.extPath_cont q
  have hs (t : ℝ) : Average.extPath q t ∈ closedBall (0:State) X.region.r := by
    rw [mem_closedBall,dist_zero_right]
    exact (q.norm_coe_le_norm _).trans hb
  unfold rhs
  apply continuous_finsetSum
  intro i _
  apply (continuous_coeff a i).smul
  unfold System.velocity
  apply (X.region.drift_cont.comp_continuous hc hs).add
  exact continuous_finsetSum _ fun j _ =>
    (continuous_const (y := v i j)).smul ((X.region.input_cont j).comp_continuous hc hs)

theorem derivative (hv : ∀ i, InCube (v i)) (X : System m) :
    ∀ᶠ z in 𝓝 (0 : Coeff ι × State), ‖path hv X z‖ ≤ X.region.r ∧
      ∀ t ∈ UnitTime, HasDerivWithinAt (Average.extPath (path hv X z))
        (rhs v X z.1 (path hv X z) t) UnitTime t := by
  have hb := small_norm (path_analytic hv X).continuousAt (path_zero hv X) X.region.rpos
  filter_upwards [hb, integral hv X] with z hz he
  refine ⟨hz.le,fun t ht => ?_⟩
  let f := rhs v X z.1 (path hv X z)
  have hc : Continuous f := continuous_rhs v z.1 hz.le
  have hder := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (0:ℝ) t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have h (x : ℝ) (hx : x ∈ UnitTime) :
      Average.extPath (path hv X z) x = z.2 + ∫ r in (0:ℝ)..x, f r := by
    rw [Average.extPath,projIcc_of_mem _ hx]
    exact he ⟨x,hx⟩
  exact (hder.const_add z.2).hasDerivWithinAt.congr h (h t ht)

def delta (hv : ∀ i, InCube (v i)) (X : System m) (a : Coeff ι) (x : State) :=
  path hv X (a,x) - System.constantPath x

theorem uniform_delta (hv : ∀ i, InCube (v i)) (X : System m) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ {a b : Coeff ι} {x y : State},
      ‖a‖ < r → ‖b‖ < r → ‖x‖ < r → ‖y‖ < r →
        ‖delta hv X a x - delta hv X b y‖ ≤ C * (‖a-b‖ + ‖a‖ * ‖x-y‖) := by
  obtain ⟨C,hC,he⟩ := Average.mixed (path_analytic hv X)
  have h₁ : Tendsto (fun z : (Coeff ι × State) × (Coeff ι × State) => z.1.2) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.snd.tendsto
  have h₂ : Tendsto (fun z : (Coeff ι × State) × (Coeff ι × State) => z.2.2) (𝓝 0) (𝓝 0) :=
    continuousAt_snd.snd.tendsto
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff_ball.mp
    (he.and ((h₁.eventually (idle hv X)).and (h₂.eventually (idle hv X))))
  refine ⟨C,r,hC,hr,?_⟩
  intro a b x y ha hb hx hy
  obtain ⟨h,he₁,he₂⟩ := hs ((a,x),b,y) (by
    simp only [mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt (max_lt ha hx) (max_lt hb hy))
  dsimp only at h he₁ he₂
  rw [he₁,he₂] at h
  exact h

end Motion
end STLC3
