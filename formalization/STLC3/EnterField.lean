/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SuffixField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
variable {m : ℕ} (X : System m) {v : Input m} (hv : InCube v)

lemma evolve_spatial :
    ∀ᶠ p in 𝓝 (0:ℝ × State), fderiv ℝ (X.evolve hv p.1) p.2 (X.velocity v p.2) =
      X.velocity v (X.evolve hv p.1 p.2) := by
  have ht : Tendsto (fun p : ℝ × State => ((0:ℝ),p)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [(X.evolve_analytic hv).eventually_analyticAt,
    continuousAt_snd.tendsto.eventually (X.evolve_deriv_zero hv),
    continuousAt_snd.tendsto.eventually X.evolve_zero_time,
    X.evolve_deriv hv,ht.eventually (X.evolve_add hv).eventually_nhds] with p ha hd he h₁ h₂
  have hφ : AnalyticAt ℝ (X.evolve hv p.1) p.2 :=
    ha.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hg := hφ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (he hv).symm
  have hh := (show HasDerivAt _ _ ((0:ℝ)+p.1) by rw [zero_add]; exact h₁).scomp
    (0:ℝ) (h := fun t => t+p.1) ((hasDerivAt_id' _).add_const p.1)
  rw [one_smul] at hh
  apply hg.unique
  apply hh.congr_of_eventuallyEq
  have hu : Tendsto (fun t : ℝ => (t,p)) (𝓝 0) (𝓝 (0,p)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact (hu.eventually h₂).mono fun _ h => h.symm

lemma evolve_relates :
    ∀ᶠ p in 𝓝 (0:ℝ × State), Relates (X.evolve hv p.1) p.2 (X.velocity v) (X.velocity v) := by
  filter_upwards [(X.evolve_analytic hv).eventually_analyticAt,
    (X.evolve_spatial hv).eventually_nhds] with p ha he
  have hu : Tendsto (fun x : State => (p.1,x)) (𝓝 p.2) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ⟨ha.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,hu.eventually he⟩

end System

namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K) (j : Fin n)

lemma suffix_enters :
    ∀ᶠ z in 𝓝 (0:ℝ × State), Relates (f.suffix z.1 j.val) z.2
      (X.vertex (i j)) (f.terminal z.1 j) := by
  have hd := (component f.dur_analytic j).continuousAt.tendsto
  rw [f.dur_zero,Pi.zero_apply] at hd
  have ht : Tendsto (fun z : ℝ × State => (f.dur z.1 j,z.2)) (𝓝 0) (𝓝 0) :=
    (hd.comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto
  have hu : Tendsto (fun z : ℝ × State => (z.1,X.evolve (corner_cube (i j)) (f.dur z.1 j) z.2))
        (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.prodMk_nhds ((X.evolve_tendsto _).comp ht)
  filter_upwards [ht.eventually (X.evolve_relates (corner_cube (i j))),
    hu.eventually (f.suffix_relates j),(f.suffix_step j).eventually_nhds] with z ha he hg
  refine (ha.comp he).congr ?_
  have hv : Tendsto (fun x : State => (z.1,x)) (𝓝 z.2) (𝓝 z) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (hv.eventually hg).mono fun _ h => h.symm

end Hierarchy.Family
end STLC3
