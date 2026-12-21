/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WordPortion
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Visit Tame.Preparation
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c : ℝ}
    {α : Type} {u : Ultrafilter α} {s : α → ℝ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] 
    {f : Family B D F i X univ K} {j k l : Fin n}

open Transport Scale

variable {κ : Type} {N : ℕ} {G : Portion κ N} {r : Fin n}
  {x y : Fin N} {D₀ : ℝ → ℝ}

namespace Drawn
variable (H : Drawn f G r)


def pullAt (x : Fin N) (s : ℝ) :=
  (fderiv ℝ H.ψ (H.χ ((H.left x).q s))).comp (G.L s).symm.toContinuousLinearMap

lemma pull_map (x : Fin N) :
    ∀ᶠ s in tiny, ∀ v, H.pullAt x s (H.mapAt x s v) = v := by
  filter_upwards [((H.left x).q_limit.eventually H.coordinates.near).filter_mono tiny_le]
    with s hs v
  simp only [pullAt,mapAt,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply,hs.cancel]

lemma pull_line (x : Fin N) : ∀ᶠ s in tiny, H.pullAt x s (G.F.point 0 1) =
    (G.c s)⁻¹ • H.line ((H.left x).q s) := by
  filter_upwards [H.units,along_pos.mp H.positive] with s he hp
  have h : (G.L s).symm (G.F.point 0 1) = (G.c s)⁻¹ • G.F.point 0 1 := by
    apply (G.L s).injective
    rw [ContinuousLinearEquiv.apply_symm_apply,map_smul,he,inv_smul_smul₀ hp.ne']
  simp only [pullAt,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,h,
    map_smul,line]

lemma end_state (x : Fin N) (s : ℝ) :
    G.state x (s,1) = G.L s (H.χ ((H.left x).q s)) := by
  change G.L s ((G.A x).q (s,1)) = _
  simp only [H.state,Sheet.convertSheet,f.last_state,left]

lemma tangent (x : Fin N) :
    ∀ᶠ s in tiny, ((G.site x 1).B s).J =
      G.w s • H.mapAt x s (radial (H.left x).q s) := by
  have ht : Tendsto (fun s => (s,(1:ℝ))) (tiny : Filter ℝ) (𝓝 (0,1)) :=
    tiny_limit.prodMk_nhds tendsto_const_nhds
  have hw := ht.eventually (f.segment_state (H.idx x) 1).eventually_analyticAt
  filter_upwards [hw,((H.left x).q_limit.eventually H.coordinates.near).filter_mono tiny_le]
    with s ha hc
  have hu : Transport.Coordinates H.χ H.ψ ((f.segment (H.idx x)).q (s,1)) := by
    rw [f.last_state]; exact hc
  have hq : AnalyticAt ℝ (G.A x).q (s,1) := by
    rw [H.state]
    exact hu.toChart.comp ha
  change delta ((G.A x).linear (G.L s) (G.d (G.l x) s) (G.c s)).q (s*G.w s) (s,1) = _
  rw [Sheet.linear_tangent hq,H.state,Transport.delta,Sheet.state_deriv hu ha]
  rw [show fderiv ℝ (f.segment (H.idx x)).q (s,1) (1,0) =
      deriv (H.left x).q s from by
    simpa only [Transport.delta,one_smul,funext (f.last_state (H.idx x)),left] using delta_eq ha 1,
    f.last_state]
  simp only [mapAt,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,radial,
    map_smul,smul_smul,mul_comm,left]

lemma velocity (x y : Fin N) :
    ∀ᶠ s in tiny, (G.slot x).field (G.Y (G.l y)) (G.d (G.l y)) s (G.state x (s,1)) =
      G.d (G.l y) s • H.mapAt x s (X.vertex (i (H.idx y)) ((H.left x).q s)) := by
  filter_upwards [((H.left x).q_limit.eventually (H.chart y).eq).filter_mono tiny_le]
    with s he
  rw [H.end_state]
  change Transport.units (G.L s) (G.d (G.l y) s) (G.Y (G.l y)) (G.L s (H.χ ((H.left x).q s))) = _
  rw [units_at,mapAt,ContinuousLinearMap.comp_apply,he]
  rfl

lemma before (x : Fin N) :
    ∀ᶠ s in tiny, (G.active x 1 s).v =
      G.d (G.l x) s • H.mapAt x s (X.vertex (i (H.idx x)) ((H.left x).q s)) :=
  H.velocity x x

include H in
lemma at_switch (he : x.val+1 = y.val) :
    ∀ᶠ s in tiny, G.state x (s,1) = G.state y (s,0) := by
  filter_upwards [(H.linked _ _ he).filter_mono tiny_le] with s hs
  exact congrArg (G.L s) hs.1

lemma next (he : x.val+1 = y.val) :
    ∀ᶠ s in tiny, (G.active y 0 s).v =
      G.d (G.l y) s • H.mapAt x s (X.vertex (i (H.idx y)) ((H.left x).q s)) := by
  filter_upwards [H.velocity x y,H.at_switch he] with s hs ht
  rw [ht] at hs
  exact hs

end Drawn
end Hierarchy.Family
end STLC3
