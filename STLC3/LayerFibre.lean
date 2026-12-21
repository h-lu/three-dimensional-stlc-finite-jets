/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LayerChoice

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy
open Times Positions Param

variable {B D n m : ℕ} {θ : Times n} {d : Fin D} {y : Fin D → ℕ}
    {X : System m} {F : Frame} {b : ℝ≥0} {i : Fin n → Label m} {j : Label m} {Q : Set State}

abbrev Unknown (D n : ℕ) := Times D × Values n
abbrev InputData (D n : ℕ) := Data (Times n) (Unknown D n)

def Condition (B : ℕ) (d : Fin D) (y : Fin D → ℕ) (F : Frame) (i : Fin n → Label m)
    (X : System m) (j : Label m) (Q : Set State) (z : InputData D n) :=
  Layers d y z.1.2.1 z.2 ∧ Evidence B d F i X j Q z.1.1 z.1.2.1 z.1.2.2 z.2

lemma condition_finite (hq : FiniteTest (fun x => x ∈ Q)) (p : Times n) (L : Plane →L[ℝ] ℝ) :
    FiniteAt (Condition B d y F i X j Q) ((p,(base d y,(0,0,L,0))),0) := by
  let W := fun z : InputData D n => z + ((p,(base d y,(0,0,L,0))),(0:ℝ))
  have ha : AnalyticAt ℝ W 0 := analyticAt_id.fun_add analyticAt_const
  have ht := (analytic_snd _).comp ha
  have hp := (analytic_fst _).comp ((analytic_fst _).comp ha)
  have hw := (analytic_snd _).comp ((analytic_fst _).comp ha)
  have hh := (analytic_fst _).comp hw
  have hv := (analytic_snd _).comp hw
  have hl := (analytic_fst _).comp hv
  have hz := (analytic_snd _).comp hv
  have hs := (analytic_fst _).comp hz
  have hg := (analytic_fst _).comp ((analytic_snd _).comp hz)
  have hd := (analytic_snd _).comp ((analytic_snd _).comp hz)
  have hρ := price_analytic hp hh B
  exact (layers_test hh ht).and ((hq.pull hs (by simp [W])).and
    ((FiniteTest.lt hl ((floor_analytic hh n).fun_pow 2)).and
      ((depth_test i _ hd B d).and (trial_test hs hg hl hρ hd ht (by simp) (by simp)))))

theorem Abundant.limit (h : Abundant B d y F i X j b Q θ) :
    ∃ L : Plane →L[ℝ] ℝ, ∃ᶠ z in fibre θ ((base d y,(0,0,L,0)) : Unknown D n),
      Condition B d y F i X j Q z := by
  obtain ⟨u,hu,hh⟩ := Sturm.ultra h
  obtain ⟨U,hU,hU'⟩ := hh.exists_mem
  choose! a v he using hU'
  have hp := eventually_mem_set.mpr hU
  have ht (s) (hs : s ∈ U) := (he s hs).2.2.2.2.2
  let g := fun s => (v s).2.2.1
  have hm : closedBall 0 (b:ℝ) ∈ (u.map g : Filter (Plane →L[ℝ] ℝ)) := by
    rw [Ultrafilter.coe_map,mem_map]
    exact hp.mono (fun s hs => by simpa [g] using (he s hs).2.1)
  obtain ⟨L,_,hL⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hm
  rw [Ultrafilter.coe_map] at hL
  have hi : Tendsto id u (𝓝 (0:ℝ)) := hu.trans nhdsWithin_le_nhds
  have ha : Tendsto a u (𝓝 (base d y)) := tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hp.mono (fun s hs => (he s hs).1.estimate)) hi)
  have hl : Tendsto (fun s => (v s).1) u (𝓝 (0:ℝ)) := squeeze_zero'
    (hp.mono (fun s hs => (ht s hs).price.1.le))
    (hp.mono (fun s hs => (ht s hs).price.2.le)) hi
  have hq : Tendsto (fun s => (v s).2.1) u (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hp.mono (fun s hs => (ht s hs).source.le)) hi)
  have hd : Tendsto (fun s => (v s).2.2.2) u (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hp.mono (fun s hs => (ht s hs).bound.le)) hi)
  have hv : Tendsto v u (𝓝 (0,0,L,0)) :=
    hl.prodMk_nhds (hq.prodMk_nhds ((show Tendsto g u (𝓝 L) from hL).prodMk_nhds hd))
  refine ⟨L,?_⟩
  rw [fibre,frequently_map]
  apply ((ha.prodMk_nhds hv).prodMk (show Tendsto id u (𝓝[>] (0:ℝ)) from hu)).frequently
  exact (hp.mono (fun s hs => ⟨(he s hs).1,(he s hs).2.2⟩)).frequently

end Hierarchy
end STLC3
