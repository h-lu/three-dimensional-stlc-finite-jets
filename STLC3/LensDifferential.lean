/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LensCoordinates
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

lemma derivative : ∀ᶠ q in 𝓝 (0:State), ∀ v,
    fderiv ℝ C.read q v =
      (C.ε * fderiv ℝ V.box.D.Y.T q v,
       C.η * fderiv ℝ V.box.D.Y.A q v,
       fderiv ℝ V.box.D.Y.Z q v -
         deriv C.tilt.ζ (C.read q).2.1 * (C.η * fderiv ℝ V.box.D.Y.A q v)) := by
  have ht : Tendsto (fun q => (C.read q).2.1) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.comp (continuousAt_snd.tendsto.comp C.read_limit)
  filter_upwards [V.box.D.Y.time.eventually_analyticAt,V.box.D.Y.axis.eventually_analyticAt,
    V.box.D.Y.height.eventually_analyticAt,ht.eventually C.tilt.analytic.eventually_analyticAt]
    with q hx hy hz ha v
  have h₁ := hx.differentiableAt.hasFDerivAt.const_smul C.ε
  have h₂ := hy.differentiableAt.hasFDerivAt.const_smul C.η
  have h₃ := hz.differentiableAt.hasFDerivAt.sub
    (ha.differentiableAt.hasDerivAt.comp_hasFDerivAt q h₂)
  exact DFunLike.congr_fun (h₁.prodMk (h₂.prodMk h₃)).fderiv v

lemma differential : ∀ᶠ q in 𝓝 (0:State), ∀ v, fderiv ℝ C.χ q v =
    Box.axes F (fderiv ℝ C.read q v) := by
  filter_upwards [C.read_an.eventually_analyticAt] with q h v
  exact DFunLike.congr_fun ((Box.axes F).hasFDerivAt.comp _ h.differentiableAt.hasFDerivAt).fderiv v

lemma relates_read (i : Label m) : Relates C.read 0 (X.vertex i) (C.vector i) := by
  refine ⟨C.read_an,?_⟩
  filter_upwards [C.derivative,V.box.D.inv.reverse] with q hd hi
  rw [hd]
  simp only [vector,u,f,g,across,climb,read,C.raised_lower,C.reflect_twice,
    Channel.longitudinal,Channel.across,Channel.climb,hi]
  rfl

lemma relates (i : Label m) : Relates C.χ 0 (X.vertex i) (C.field i) := by
  refine ⟨C.coordinates.toChart,?_⟩
  filter_upwards [C.differential,(C.relates_read i).eq] with q hd he
  rw [hd,he]
  simp only [χ,field,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply]

lemma relates_write (i : Label m) : Relates C.write 0 (C.vector i) (X.vertex i) := by
  refine ⟨C.write_an,?_⟩
  filter_upwards [C.return_space,C.write_limit.eventually (C.relates_read i).eq,
    C.write_limit.eventually C.return_state.eventually_nhds,
    C.write_limit.eventually C.read_an.eventually_analyticAt,
    C.write_an.eventually_analyticAt] with v hv he hr ha hb
  have hh : HasFDerivAt C.write (fderiv ℝ C.write v) (C.read (C.write v)) := by
    rw [hv]; exact hb.differentiableAt.hasFDerivAt
  have hc := (hh.comp _ ha.differentiableAt.hasFDerivAt).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq hr)
  rw [hv] at he
  rw [← he]
  exact DFunLike.congr_fun hc _

end Lens
end FastSector

end STLC3
