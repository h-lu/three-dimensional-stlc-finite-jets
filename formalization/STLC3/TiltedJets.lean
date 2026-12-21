/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CalibratedBox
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

lemma raised_axis (x : ℝ) : C.raised (x,0) = (x,0) := by simp [raised,C.tilt.zero]

lemma axis_order (hr : AxisChoice.Ready F X) (ho : V.order i = some k) :
    ∃ a c, a ≠ 0 ∧ Leading k (fun x => C.f i (x,0)) a ∧
      Leading k (fun x => C.g i (x,0)) c := by
  obtain ⟨a,c,ha,hf,hg⟩ := C.leading hr ho
  have h : Leading 0 (fun _ => deriv C.tilt.ζ 0) (deriv C.tilt.ζ 0) :=
    Leading.of_analytic analyticAt_const
  have hu := hg.sub (by simpa using h.smul hf :
    Leading k (fun x => deriv C.tilt.ζ 0 * C.across i (x,0)) (deriv C.tilt.ζ 0 * a))
  refine ⟨a,c-deriv C.tilt.ζ 0*a,ha,?_,?_⟩
  · simpa only [f,C.raised_axis] using hf
  simpa only [g,f,C.raised_axis,Prod.fst_zero] using hu

lemma axis_zero (hr : AxisChoice.Ready F X) (ho : V.order i = none) :
    ∀ᶠ x in 𝓝 (0:ℝ), C.f i (x,0) = 0 ∧ C.g i (x,0) = 0 := by
  have ht : Tendsto (fun x => C.ε*x) (𝓝 0) (𝓝 0) := by
    simpa using! (tendsto_const_nhds (x := C.ε)).mul (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0))
  filter_upwards [ht.eventually (V.infinite_order hr ho)] with x hx
  have hf : V.box.D.across (corner i) (C.ε*x,0,0) = 0 := congrArg Prod.fst hx
  have hg : V.box.D.climb (corner i) (C.ε*x,0,0) = 0 := congrArg Prod.snd hx
  simp [f,g,C.raised_axis,across,climb,reflect,hf,hg]

lemma still (hz : X.vertex i 0 = 0) :
    C.u i 0 = 0 ∧ C.f i 0 = 0 ∧ C.g i 0 = 0 := by
  obtain ⟨hu,hf,hg⟩ := V.box.D.still_zero (v := corner i) hz
  simp [u,f,g,climb,across,hu,hf,hg]

lemma ref_vector : ∀ᶠ z in 𝓝 (0:Space), C.vector V.ref.val z = (C.ε,0) := by
  have ht : Tendsto (fun z => Box.axes F (C.reflect (C.raised z))) (𝓝 0) (𝓝 0) := by
    simpa using! ((Box.axes F).continuous.continuousAt.comp
      ((C.reflect_an _).continuousAt.comp C.raised_an.continuousAt)).tendsto
  filter_upwards [ht.eventually V.box.ref_field] with z hz
  simp only [Box.field,ContinuousLinearEquiv.symm_apply_apply] at hz
  have hx := congrArg F.X₁ hz
  have hy := congrArg F.Y₁ hz
  have hh := congrArg F.Z hz
  simp only [Box.first_axis,Box.second_axis,Box.third_axis,Channel.pair] at hx hy hh
  simp at hx hy hh
  simp [vector,u,f,g,across,climb,hx,hy,hh]

end Lens
end FastSector

end STLC3
