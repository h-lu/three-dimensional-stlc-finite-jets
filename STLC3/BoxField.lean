/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BoxChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector.Box
open MonotoneChart Turn
variable {m : ℕ} {X : System m} {F : Frame} {U : Direction F X} {a : FastLabel F X}
    (D : Box U a) {i j : Label m} {q w : State} {t : ℝ}

/-- Coordinates of an arbitrary vertex, also for a slow letter. -/
def field (i : Label m) : Field := fun q =>
  let z := (axes F).symm q
  axes F (D.D.longitudinal (corner i) z,D.D.pair (corner i) z)

lemma analytic_field (i : Label m) : AnalyticAt ℝ (D.field i) 0 := by
  exact ((axes F).analyticAt _).comp
    (((D.D.longitudinal_an (corner i)).prod (D.D.pair_an (corner i))).comp_of_eq
      ((axes F).symm.analyticAt _) (map_zero _))

lemma relates (i : Label m) : Relates D.χ 0 (X.vertex i) (D.field i) := by
  refine ⟨D.coordinates.toChart,?_⟩
  filter_upwards [D.differential,D.D.inv.reverse] with q hd hr
  rw [hd]
  simp only [field,χ,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply,
    Channel.longitudinal,Channel.pair,Channel.across,Channel.climb,hr]
  rfl

lemma field_zero (hz : X.vertex i 0 = 0) : D.field i 0 = 0 := by
  have he := (D.relates i).atPoint
  rwa [hz,map_zero,D.χ_zero,eq_comm] at he

lemma speed (b : FastLabel F X) : F.X₁ (D.field b 0) ≠ 0 := by
  simp only [field,map_zero,first_axis,Channel.longitudinal,D.D.inv.zero]
  exact D.moving b

lemma ref_field : D.field a.val =ᶠ[𝓝 0] (fun _ => F.ex) := by
  have ht : Tendsto D.ψ (𝓝 0) (𝓝 0) := by
    have h := D.coordinates.fromChart
    rw [D.χ_zero] at h
    simpa using h.continuousAt.tendsto
  filter_upwards [ht.eventually D.straight,ht.eventually (D.D.axis.stationary D.D.Y.axis),
    ht.eventually (D.D.level.stationary D.D.Y.height)] with q hx hy hz
  change axes F (rate X a D.D.Y.T (D.ψ q),rate X a D.D.Y.A (D.ψ q),
    rate X a D.D.Y.Z (D.ψ q)) = F.ex
  rw [hx,hy,hz,axial,one_smul]

lemma across (i : Label m) (t : ℝ) :
    F.Y₁ (D.field i (t • F.ex)) = D.D.across (corner i) (t,0) := by
  rw [field,← axial,ContinuousLinearEquiv.symm_apply_apply,second_axis]
  rfl

lemma climb (i : Label m) (t : ℝ) :
    F.Z (D.field i (t • F.ex)) = D.D.climb (corner i) (t,0) := by
  rw [field,← axial,ContinuousLinearEquiv.symm_apply_apply,third_axis]
  rfl

lemma projected_state (q : State) : F.P (D.χ q) = D.π q := by
  change F.P (F.point (Channel.screen (D.D.Y.read q)) (D.D.Y.Z q)) = _
  rw [Frame.P_point]
  rfl

lemma projected_deriv : ∀ᶠ q in 𝓝 (0:State), ∀ w,
    F.P (fderiv ℝ D.χ q w) = fderiv ℝ D.π q w := by
  filter_upwards [D.coordinates.toChart.eventually_analyticAt] with q h w
  have eq : F.P ∘ D.χ = D.π := funext D.projected_state
  rw [← eq,fderiv_comp q F.P.differentiableAt h.differentiableAt,F.P.hasFDerivAt.fderiv]
  rfl

end FastSector.Box

end STLC3
