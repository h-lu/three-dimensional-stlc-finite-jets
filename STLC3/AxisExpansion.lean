/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AxisTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace AxisChoice
open MonotoneChart
variable {m : ℕ} {X : System m} {i j : Label m} {v : Input m} {e w : State}
    {J : Axis} {k : ℕ} {F : Frame}

variable {D : Channel F X i} {p : State → ℝ}


section Component
variable (hs : D.Straight) (hp : AnalyticAt ℝ p 0) (hi : Integral X i p)
    (hj : J (X.vertex i 0) ≠ 0)
include hs hp hi hj

lemma component_eq (v : Input m) :
    ∀ᶠ s in 𝓝 0, fderiv ℝ p (D.core s) (X.velocity v (D.core s)) =
      (J (X.vertex i (flow X i 0 s)))⁻¹ *
        fderiv ℝ p (flow X i 0 s) (residual X i v J s) := by
  have ht := ((J.continuous.continuousAt.comp (X.velocity_analytic (corner i)).continuousAt).eventually
    (eventually_ne_nhds hj))
  filter_upwards [core hs,(axis_limit X i).eventually (hi.stationary hp),
    (axis_limit X i).eventually ht] with s hc he ht
  change J (X.vertex i (flow X i 0 s)) ≠ 0 at ht
  unfold rate at he
  simp only [hc,residual,map_sub,map_smul,he,mul_zero,sub_zero,smul_eq_mul]
  rw [inv_mul_cancel_left₀ ht]

lemma component_leading (h : Leading k (residual X i v J) w) :
    Leading k (fun s => fderiv ℝ p (D.core s) (X.velocity v (D.core s)))
      ((J (X.vertex i 0))⁻¹ * fderiv ℝ p 0 w) := by
  have ha := (X.velocity_analytic (corner i)).comp_of_eq (along_axis X i) (flow_zero X i)
  have he : AnalyticAt ℝ (fun s => (J (X.vertex i (flow X i 0 s)))⁻¹) 0 :=
    ((J.analyticAt _).comp ha).inv (by
      change J (X.vertex i (flow X i 0 0)) ≠ 0
      rw [flow_zero]
      exact hj)
  have hb := h.clm (A := fun s => fderiv ℝ p (flow X i 0 s))
    (hp.fderiv.comp_of_eq (along_axis X i) (flow_zero X i))
  have hd := (Leading.of_analytic he).smul hb
  rw [zero_add,flow_zero,smul_eq_mul] at hd
  exact hd.congr (EventuallyEq.symm (component_eq hs hp hi hj v))

end Component

def Order (D : Channel F X i) (v : Input m) (n : Option ℕ) : Prop :=
  match n with
  | none => ∀ᶠ s in 𝓝 (0:ℝ), D.pair v (s,0) = 0
  | some h => ∃ c b : ℝ, c ≠ 0 ∧ Leading h (fun s => D.across v (s,0)) c ∧
      Leading h (fun s => D.climb v (s,0)) b

theorem order (hr : Ready F X) (hs : D.Straight) (hv : v ∈ inputs X) :
    ∃ n, Order D v n := by
  have hf : X.vertex i 0 ≠ 0 := fun h => D.initial_ne (by rw [h,map_zero])
  obtain ⟨J,hJ,h⟩ := hr i v hv hf
  rcases h with he|⟨k,w,hh,hw,hn⟩
  · refine ⟨none,?_⟩
    change ∀ᶠ s in 𝓝 (0:ℝ), D.pair v (s,0) = 0
    filter_upwards [component_eq hs D.Y.axis D.axis hJ v,component_eq hs D.Y.height D.level hJ v,
      he] with s ha hz he
    rw [he,map_zero,mul_zero] at ha hz
    exact Prod.ext ha hz
  exact ⟨some k,_,_,mul_ne_zero (inv_ne_zero hJ) (independent D hJ hw (vanishes hh) hn),
    component_leading hs D.Y.axis D.axis hJ hh,
    component_leading hs D.Y.height D.level hJ hh⟩

end AxisChoice
end STLC3
