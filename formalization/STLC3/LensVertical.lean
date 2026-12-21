/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FocusRescaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.FlowWord
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {i j : Label m} {ν : Power} {κ : Type}
open MonotoneChart
variable {k : ℕ} {b : Bool}

namespace Lens
variable (C : Lens V)

def normal (q : State) := fderiv ℝ C.write (C.read q) (0,0,1)

lemma normal_an : AnalyticAt ℝ C.normal 0 :=
  analytic_eval (C.write_an.fderiv.comp_of_eq C.read_an C.read_zero) analyticAt_const

lemma write_eq : ∀ᶠ z in 𝓝 (0:Space), ∀ v, fderiv ℝ C.write z v =
    fderiv ℝ C.ψ (Box.axes F z) (Box.axes F v) := by
  have ht : Tendsto (Box.axes F) (𝓝 0) (𝓝 0) := by
    simpa using ((Box.axes F).continuous.continuousAt (x := 0)).tendsto
  have ha := C.coordinates.fromChart
  rw [C.χ_zero] at ha
  filter_upwards [ht.eventually ha.eventually_analyticAt] with z hz v
  have he : C.ψ ∘ Box.axes F = C.write := by ext; simp [ψ]
  have hd := DFunLike.congr_fun (hz.differentiableAt.hasFDerivAt.comp _
    (Box.axes F).hasFDerivAt).fderiv v
  rw [he] at hd
  exact hd

lemma normal_zero : C.normal 0 = F.ez := by
  rw [normal,C.read_zero,C.write_eq.self_of_nhds,map_zero,Box.upright,C.vertical]

lemma write_read : ∀ᶠ q in 𝓝 (0:State), ∀ u, fderiv ℝ C.write (C.read q)
    (fderiv ℝ C.read q u) = u := by
  filter_upwards [C.read_limit.eventually C.write_eq,C.coordinates.near,C.differential]
    with q he hc hd u
  rw [he,← hd]
  exact hc.cancel _

end Lens
end FastSector

namespace FastSector.PlaneWeight
open MonotoneChart Transport Transport.Sheet
variable {w : PlaneWeight} {t L : ℕ} {s : ℝ} {v u : Space}

def view (F : Frame) : Space →L[ℝ] STLC3.Plane := F.P.comp (Box.axes F).toContinuousLinearMap

lemma view_first (F : Frame) (v : Space) : view F v 0 = v.1 := Box.first_axis F v
lemma view_second (F : Frame) (v : Space) : view F v 1 = v.2.1 := Box.second_axis F v

lemma view_det (F : Frame) (u v : Space) : Turn.det (view F u) (view F v) =
    u.1*v.2.1 - u.2.1*v.1 := by rw [Turn.det,view_first,view_first,view_second,view_second]

lemma view_vertical {F : Frame} (hv : view F v = 0) : v = v.2.2 • ((0,0,1):Space) := by
  have hx : v.1 = 0 := (view_first F v).symm.trans (congrArg (fun x : STLC3.Plane => x 0) hv)
  have hy : v.2.1 = 0 := (view_second F v).symm.trans (congrArg (fun x : STLC3.Plane => x 1) hv)
  ext <;> simp [hx,hy]

end FastSector.PlaneWeight

end STLC3
