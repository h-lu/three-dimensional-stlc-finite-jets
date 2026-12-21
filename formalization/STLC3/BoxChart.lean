/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FrameBasis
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

/-- Use the original frame to express the three flow-box coordinates as
a state. The longitudinal coordinate increases at speed one along a. -/
def axes (F : Frame) : Space ≃L[ℝ] State := Frame.layout.trans F.symm

lemma first_axis (F : Frame) (z : Space) : F.X₁ (axes F z) = z.1 := by
  simp [axes,Frame.first_coord,Frame.P,Frame.layout,Channel.screen_eq,basis]

lemma second_axis (F : Frame) (z : Space) : F.Y₁ (axes F z) = z.2.1 := by
  simp [axes,Frame.second_coord,Frame.P,Frame.layout,Channel.screen_eq,basis]

lemma third_axis (F : Frame) (z : Space) : F.Z (axes F z) = z.2.2 := by
  simp [axes,Frame.Z,Frame.layout]

lemma axial (F : Frame) (t : ℝ) : axes F (t,0,0) = t • F.ex := by
  apply F.by_coords <;> simp [first_axis,second_axis,third_axis]

lemma upright (F : Frame) : axes F (0,0,1) = F.ez := by
  apply F.by_coords <;> simp [first_axis,second_axis,third_axis]

def χ : Field := (axes F) ∘ D.D.Y.read
def ψ : Field := D.D.I ∘ (axes F).symm

@[simp] lemma χ_zero : D.χ 0 = 0 := by simp [χ]
@[simp] lemma ψ_zero : D.ψ 0 = 0 := by simp [ψ,D.D.inv.zero]

lemma first_coord (q : State) : F.X₁ (D.χ q) = D.D.Y.T q := first_axis F _
lemma second_coord (q : State) : F.Y₁ (D.χ q) = D.D.Y.A q := second_axis F _
lemma third_coord (q : State) : F.Z (D.χ q) = D.D.Y.Z q := third_axis F _

lemma core (t : ℝ) : D.ψ (t • F.ex) = D.D.core t := by
  rw [ψ,Function.comp_apply,← axial,ContinuousLinearEquiv.symm_apply_apply]
  rfl

lemma coordinates : Transport.Coordinates D.χ D.ψ 0 := by
  constructor
  · exact ((axes F).analyticAt _).comp D.D.Y.analytic
  · rw [D.χ_zero]
    exact D.D.inv.regular.comp_of_eq ((axes F).symm.analyticAt _) (map_zero _)
  · simpa only [ψ,χ,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply]
      using D.D.inv.reverse
  rw [D.χ_zero]
  have ht : Tendsto (axes F).symm (𝓝 0) (𝓝 0) := by
    simpa using (axes F).symm.continuous.continuousAt (x := 0) |>.tendsto
  filter_upwards [ht.eventually D.D.inv.hit] with q he
  simp [χ,ψ,he]

lemma differential : ∀ᶠ q in 𝓝 (0:State), ∀ w, fderiv ℝ D.χ q w =
    axes F (fderiv ℝ D.D.Y.T q w,fderiv ℝ D.D.Y.A q w,fderiv ℝ D.D.Y.Z q w) := by
  filter_upwards [D.D.Y.time.eventually_analyticAt,D.D.Y.axis.eventually_analyticAt,
    D.D.Y.height.eventually_analyticAt] with q ht ha hz w
  exact DFunLike.congr_fun ((axes F).hasFDerivAt.comp q
    (ht.differentiableAt.hasFDerivAt.prodMk
      (ha.differentiableAt.hasFDerivAt.prodMk hz.differentiableAt.hasFDerivAt))).fderiv w

lemma vertical_inverse : fderiv ℝ D.ψ 0 F.ez = F.ez := by
  have he := D.coordinates.cancel F.ez
  have h : fderiv ℝ D.χ 0 F.ez = F.ez := by
    rw [D.differential.self_of_nhds,D.D.height.fderiv,← D.D.matrix,Frame.ez,D.D.up,upright]
    rfl
  rwa [D.χ_zero,h] at he

lemma height (w : State) : F.Z (fderiv ℝ D.ψ 0 w) = F.Z w := by
  have hc := D.coordinates
  have hr := hc.fromChart.differentiableAt.hasFDerivAt
  rw [D.χ_zero] at hr
  have hl := hc.toChart.differentiableAt.hasFDerivAt
  have hd := hc.right
  rw [D.χ_zero] at hd
  have ht := (show HasFDerivAt D.χ (fderiv ℝ D.χ 0) (D.ψ 0) by rwa [D.ψ_zero]).comp 0 hr
  have he := DFunLike.congr_fun (ht.unique ((hasFDerivAt_id _).congr_of_eventuallyEq hd)) w
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at he
  rw [D.differential.self_of_nhds] at he
  exact ((third_axis F _).trans (by rw [D.D.height.fderiv])).symm.trans (congrArg F.Z he)

end FastSector.Box

end STLC3
