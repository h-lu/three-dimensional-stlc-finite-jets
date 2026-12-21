/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AxisShear
import Mathlib.Tactic.Module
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


lemma axis_limit (X : System m) (i : Label m) :
    Tendsto (flow X i 0) (𝓝 0) (𝓝 0) := by
  simpa only [flow_zero] using (along_axis X i).continuousAt.tendsto

lemma time (hs : D.Straight) :
    ∀ᶠ t in 𝓝 (0:ℝ), D.Y.T (flow X i 0 t) = t := by
  let g := fun t => D.Y.T (flow X i 0 t) - t
  have ht : Tendsto (fun t : ℝ => (t,(0:State))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt g 0 t := by
    filter_upwards [ht.eventually (measured X i D.Y.time),(axis_limit X i).eventually hs] with t hd he
    change HasDerivAt _ (rate X i D.Y.T (flow X i 0 t)) t at hd
    rw [he] at hd
    simpa only [sub_self] using! hd.sub (hasDerivAt_id' t)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp hh
  filter_upwards [ball_mem_nhds (0:ℝ) hr] with t ht
  have he := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℝ) r).isPreconnected
    (fun t ht => (h t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (h t ht).deriv) ht (mem_ball_self hr)
  exact sub_eq_zero.mp (he.trans (by simp [g,flow_zero,D.Y.base.1]))

lemma core (hs : D.Straight) : D.core =ᶠ[𝓝 0] flow X i 0 := by
  have ht : Tendsto (fun t : ℝ => (t,(0:State))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually D.axis,ht.eventually D.level,time hs,
    (axis_limit X i).eventually D.inv.reverse] with t ha hz he hr
  have hh : D.Y.read (flow X i 0 t) = (t,0,0) :=
    Prod.ext he (Prod.ext (ha.trans D.Y.base.2.1) (hz.trans D.Y.base.2.2))
  rwa [hh] at hr

lemma independent (D : Channel F X i)
    (hJ : J (X.vertex i 0) ≠ 0) (hw : w ≠ 0) (hz : J w = 0)
    (he : F.point 0 1 ∉ Submodule.span ℝ {X.vertex i 0,w}) :
    fderiv ℝ D.Y.A 0 w ≠ 0 := by
  intro ha
  let a := fderiv ℝ D.Y.T 0 w / rate X i D.Y.T 0
  have h : w = a • X.vertex i 0 + F.Z w • F.point 0 1 := by
    apply D.L.injective
    rw [map_add,map_smul,map_smul,D.initial,D.up,D.matrix,ha]
    ext <;> simp [a,div_mul_cancel₀ _ D.fast.ne']
  have hn : F.Z w ≠ 0 := by
    intro h₀
    rw [h₀,zero_smul,add_zero] at h
    rw [h,map_smul,smul_eq_mul] at hz
    rw [(mul_eq_zero.mp hz).resolve_right hJ,zero_smul] at h
    exact hw h
  apply he
  rw [← Submodule.smul_mem_iff _ hn]
  exact Submodule.mem_span_pair.mpr ⟨-a,1,by
    rw [one_smul,neg_smul,← eq_neg_add_iff_add_eq.mpr h.symm]⟩

end AxisChoice
end STLC3
