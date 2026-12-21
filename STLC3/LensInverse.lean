/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LensDifferential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

lemma Transport.Coordinates.recover {χ ψ : Field} {q : State} (hc : Coordinates χ ψ q)
    (v : State) : fderiv ℝ χ q (fderiv ℝ ψ (χ q) v) = v := by
  have ht : HasFDerivAt χ (fderiv ℝ χ q) (ψ (χ q)) := by
    rw [hc.inverse]; exact hc.toChart.differentiableAt.hasFDerivAt
  exact DFunLike.congr_fun ((ht.comp _ hc.fromChart.differentiableAt.hasFDerivAt).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq hc.right)) v

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.FlowWord
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {i j : Label m} {ν : Power} {κ : Type}
open MonotoneChart
variable {k : ℕ} {b : Bool}

namespace Lens
variable (C : Lens V)

lemma change_basis : ∀ᶠ q in 𝓝 (0:State), ∀ v,
    fderiv ℝ C.χ q v =
      let w := fderiv ℝ V.box.χ q v
      Box.axes F (C.ε * F.X₁ w,C.η * F.Y₁ w,
        F.Z w - deriv C.tilt.ζ (C.read q).2.1 * (C.η * F.Y₁ w)) := by
  filter_upwards [C.derivative,C.differential,V.box.differential] with q ha hb hc v
  rw [hb,ha,hc]
  simp only [Box.first_axis,Box.second_axis,Box.third_axis]

lemma back_x : ∀ᶠ q in 𝓝 (0:State),
    fderiv ℝ C.ψ (C.χ q) F.ex = C.ε • fderiv ℝ V.box.ψ (V.box.χ q) F.ex := by
  filter_upwards [C.change_basis,V.box.coordinates.near,C.coordinates.near] with q he hv hc
  have hh := hc.cancel (C.ε • fderiv ℝ V.box.ψ (V.box.χ q) F.ex)
  rw [he,map_smul,hv.recover] at hh
  simpa [← mul_assoc,C.ε_sq,Box.axial] using hh

lemma back_z : ∀ᶠ q in 𝓝 (0:State),
    fderiv ℝ C.ψ (C.χ q) F.ez = fderiv ℝ V.box.ψ (V.box.χ q) F.ez := by
  filter_upwards [C.change_basis,V.box.coordinates.near,C.coordinates.near] with q he hv hc
  have hh := hc.cancel (fderiv ℝ V.box.ψ (V.box.χ q) F.ez)
  rw [he,hv.recover] at hh
  simpa [Box.upright] using hh

lemma vertical : fderiv ℝ C.ψ 0 F.ez = F.ez := by
  simpa using C.back_z.self_of_nhds.trans
    (by rw [V.box.χ_zero,V.box.vertical_inverse] : _ = F.ez)

end Lens
end FastSector

end STLC3
