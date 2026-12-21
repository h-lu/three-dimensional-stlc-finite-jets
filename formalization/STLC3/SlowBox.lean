/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FixedPass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular Division
namespace Channel
variable {m : ℕ} {F : Frame} {X : System m} {i : Label m} (D : Channel F X i)
  {v : Input m} (hv : InCube v) {u : Input m} {t s r x z a b c e C L M : ℝ}
  {k n : ℕ} {p : Pair} {w : Space} {Q P : ℝ → State} {A B H T U Z : ℝ → ℝ}

/-- Components of the second field in the fixed flow box. -/
def longitudinal (v : Input m) (w : Space) := D.axial (X.velocity v) (D.I w)
def across (v : Input m) (w : Space) := D.transverse (X.velocity v) (D.I w)
def climb (v : Input m) (w : Space) := D.vertical (X.velocity v) (D.I w)
def pair (v : Input m) (w : Space) := (D.across v w,D.climb v w)

lemma longitudinal_an (v : Input m) : AnalyticAt ℝ (D.longitudinal v) 0 :=
  (analytic_eval D.Y.time.fderiv (X.velocity_analytic v)).comp_of_eq D.inv.regular D.inv.zero

lemma across_an (v : Input m) : AnalyticAt ℝ (D.across v) 0 :=
  (analytic_eval D.Y.axis.fderiv (X.velocity_analytic v)).comp_of_eq D.inv.regular D.inv.zero

lemma climb_an (v : Input m) : AnalyticAt ℝ (D.climb v) 0 :=
  (analytic_eval D.Y.height.fderiv (X.velocity_analytic v)).comp_of_eq D.inv.regular D.inv.zero

lemma pair_an (v : Input m) : AnalyticAt ℝ (D.pair v) 0 :=
  (D.across_an v).prod (D.climb_an v)

lemma still_zero (hz : X.velocity v 0 = 0) :
    D.longitudinal v 0 = 0 ∧ D.across v 0 = 0 ∧ D.climb v 0 = 0 := by
  simp [longitudinal,across,climb,axial,transverse,vertical,component,D.inv.zero,hz]

/-- The middle motion of the three-piece trial, with independent
elapsed time and initial longitudinal coordinate. -/
def launch (p : Pair) := X.evolve hv p.1 (D.core p.2)
def track (p : Pair) := D.Y.read (D.launch hv p)

lemma launch_an : AnalyticAt ℝ (D.launch hv) 0 :=
  X.evolve_comp_analytic hv (analytic_fst _) (D.core_analytic.comp_of_eq (analytic_snd _) rfl)
    rfl D.core_zero

@[simp] lemma launch_zero : D.launch hv 0 = 0 := by simp [launch]
lemma launch_limit : Tendsto (D.launch hv) (𝓝 0) (𝓝 0) :=
  by simpa using (D.launch_an hv).continuousAt.tendsto

lemma track_an : AnalyticAt ℝ (D.track hv) 0 :=
  D.Y.analytic.comp_of_eq (D.launch_an hv) (D.launch_zero hv)

@[simp] lemma track_zero : D.track hv 0 = 0 := by simp [track]

lemma track_limit : Tendsto (D.track hv) (𝓝 0) (𝓝 0) :=
  by simpa using (D.track_an hv).continuousAt.tendsto

lemma track_base : ∀ᶠ x in 𝓝 (0:ℝ), D.track hv (0,x) = (x,0,0) := by
  filter_upwards [D.core_limit.eventually X.evolve_zero_time,D.core_coords] with x hh hx
  simp only [track,launch,hh hv,Coordinates.read,hx.1,hx.2.1,hx.2.2]

lemma track_rest (hz : X.velocity v 0 = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), D.track hv (t,0) = 0 := by
  filter_upwards [System.evolve_stationary hv hz] with t ht
  simp [track,launch,ht]

lemma track_factor (hz : X.velocity v 0 = 0) :
    ∃ R : Pair → ℝ, AnalyticAt ℝ R 0 ∧ R 0 = 1 ∧
      ∀ᶠ p in 𝓝 (0:Pair), (D.track hv p).1 = p.2 * R p := by
  obtain ⟨R,hR,he,hh⟩ := Division.last (f := fun p => (D.track hv p).1)
    ((analytic_fst _).comp (D.track_an hv))
    ((D.track_rest hv hz).mono fun _ h => congrArg Prod.fst h)
  refine ⟨R,hR,?_,hh⟩
  have h : (fun x => (D.track hv (0,x)).1) =ᶠ[𝓝 (0:ℝ)] id :=
    (D.track_base hv).mono fun _ h => congrArg Prod.fst h
  exact he.trans (h.deriv_eq.trans (deriv_id _))

end Channel
end MonotoneChart
end STLC3
