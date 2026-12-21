/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LensFocus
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


open PlaneWeight Tame.Preparation
variable {C : Lens V} {w : PlaneWeight} {t L : ℕ}
namespace Focus
variable (P : Focus C w t L)

lemma push (D : C.Model w t L i) : ∀ᶠ z in 𝓝 (0:ℝ × Space),
    fderiv ℝ (fun u => P.φ (z.1,u)) z.2 (P.field D z) =
      z.1^(V.δ w i) • X.vertex i (P.φ z) := by
  have ht := P.lift_an.continuousAt.tendsto
  rw [P.lift_zero] at ht
  filter_upwards [P.site_limit.eventually C.write_an.eventually_analyticAt,
    ht.eventually (D.equation P.height),P.site_limit.eventually (C.relates_write i).eq]
    with z ha he hr
  rw [(P.spatial _ _ ha).fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ C.write (P.site z)
    (w.D 0 L (P.lift z).1 (D.field (P.lift z))) = _
  rw [he,map_smul]
  exact congrArg (z.1^(V.δ w i) • ·) hr

lemma relates (D : C.Model w t L i) : ∀ᶠ z in 𝓝 (0:ℝ × Space),
    Relates (fun u => P.φ (z.1,u)) z.2 (fun u => P.field D (z.1,u))
      (z.1^(V.δ w i) • X.vertex i) := by
  filter_upwards [P.φ_an.eventually_analyticAt,(P.push D).eventually_nhds] with z ha he
  have hh : AnalyticAt ℝ (fun u => (z.1,u)) z.2 := analyticAt_const.prod analyticAt_id
  exact ⟨ha.comp_of_eq hh rfl,hh.continuousAt.eventually he⟩

lemma scale (D : C.Model w t L i) :
    Rescaled tiny X (corner i) P.φ (fun s => s^(V.δ w i)) (P.field D) := by
  have ht := P.φ_an.continuousAt.tendsto
  rw [P.φ_zero] at ht
  exact ⟨Coupled.Tube.box_pack (P.field_an D),ht.comp Coupled.Tube.box_zero,
    ⟨_,tiny_limit.pow _⟩,Coupled.Tube.box_zero.eventually (P.relates D)⟩

lemma slope (D : C.Model w t L i) (v : Space) :
    fderiv ℝ (P.field D) 0 (0,v) = fderiv ℝ D.limit (P.q 0) (PlaneWeight.H t 0 v) := by
  have ha : HasFDerivAt (fun x => ((0:ℝ),x))
      ((0 : Space →L[ℝ] ℝ).prod (.id ℝ Space)) 0 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have h₁ := (P.field_an D).differentiableAt.hasFDerivAt.comp (f := fun x : Space => ((0:ℝ),x)) _ ha
  have he : HasFDerivAt (fun x => P.q 0 + PlaneWeight.H t 0 x) (PlaneWeight.H t 0) 0 :=
    (PlaneWeight.H t 0).hasFDerivAt.const_add _
  have hd : HasFDerivAt D.limit (fderiv ℝ D.limit (P.q 0)) (P.q 0 + PlaneWeight.H t 0 0) := by
    rw [map_zero,add_zero]
    exact (D.limit_an P.height).differentiableAt.hasFDerivAt
  have h₂ := hd.comp (f := fun x => P.q 0 + PlaneWeight.H t 0 x) _ he
  exact DFunLike.congr_fun (h₁.unique h₂) v

end Focus
end FastSector

end STLC3
