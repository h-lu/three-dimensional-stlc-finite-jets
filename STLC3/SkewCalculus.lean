/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SkewIdentity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame.Preparation Tame.OnStrip SecondOrder

namespace Skew
variable {L : Axis} {q j t v w : ℝ → State} {V W : Field}
    {r M N : Value tiny} {s : ℝ} {A B : ℝ → Matrix}

lemma analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j v : E → State} {z : E} (L : Axis) (hj : AnalyticAt ℝ j z) (hv : AnalyticAt ℝ v z) :
    AnalyticAt ℝ (fun z => skew L (j z) (v z)) z :=
  (((L.analyticAt _).comp hj).fun_smul hv).fun_sub (((L.analyticAt _).comp hv).fun_smul hj)

lemma derivative {a b : State} (L : Axis) (hj : HasDerivAt j a s) (hv : HasDerivAt v b s) :
    HasDerivAt (fun z => skew L (j z) (v z))
      (skew L a (v s) + skew L (j s) b) s := by
  convert ((L.hasFDerivAt.comp_hasDerivAt _ hj).smul hv).sub
    ((L.hasFDerivAt.comp_hasDerivAt _ hv).smul hj) using 1
  · rfl
  simp only [skew,Function.comp_apply]
  module

lemma euler (L : Axis) (hj : DifferentiableAt ℝ j s) (hv : DifferentiableAt ℝ v s) :
    radial (fun t => skew L (j t) (v t)) s =
      skew L (radial j s) (v s) + skew L (j s) (radial v s) := by
  rw [radial,(derivative L hj.hasDerivAt hv.hasDerivAt).deriv]
  simp only [radial,skew,map_smul,smul_eq_mul]
  module

lemma compose (hq : DifferentiableAt ℝ q s) (hw : DifferentiableAt ℝ W (q s)) :
    radial (fun t => W (q t)) s = fderiv ℝ W (q s) (radial q s) := by
  have he : HasDerivAt (fun t => W (q t)) (fderiv ℝ W (q s) (deriv q s)) s :=
    hw.hasFDerivAt.comp_hasDerivAt _ hq.hasDerivAt
  rw [radial,he.deriv,radial,map_smul]

lemma bounded (L : Axis) (hj : mag tiny j ≲ₐ r) (hv : mag tiny v ≲ₐ M) :
    mag tiny (fun s => skew L (j s) (v s)) ≲ₐ r*M :=
  mag_difference (smul_bound (fixed_row _ hj) hv)
    (by rw [mul_comm r]; exact smul_bound (fixed_row _ hv) hj)

lemma field_bound (hq : Tendsto q (tiny : Filter ℝ) (𝓝 0))
    (hw : AnalyticAt ℝ W 0) (hz : W 0 = 0) : mag tiny (fun s => W (q s)) ≲ₐ mag tiny q := by
  obtain ⟨D,hD,_,he⟩ := Average.factor hw
  have ht : Tendsto (fun s => (q s,(0:State))) (tiny : Filter ℝ) (𝓝 0) :=
    hq.prodMk_nhds tendsto_const_nhds
  have hd := mag_limit (hD.continuousAt.tendsto.comp ht)
  have hh : (fun s => W (q s)) =ᶠ[tiny] (fun s => D (q s,0) (q s)) := by
    filter_upwards [ht.eventually he] with s hs
    simpa [hz] using hs
  rw [mag_eq hh]
  exact (below (mag_nn _ _) (mag_apply _ _ _)).trans (hd.bounded _)

end Skew
end Transport
end STLC3
