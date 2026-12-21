/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SpatialDiagonal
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
variable {C : Lens V} {w : PlaneWeight} {t L : ℕ}
open PlaneWeight
namespace Model
variable (A : C.Model w t L i) {v : Space}

lemma equation (hv : Ground t v) : ∀ᶠ z in 𝓝 ((0:ℝ),v),
    w.D 0 L z.1 (A.field z) = z.1^(V.δ w i) • C.vector i (w.D t L z.1 z.2) := by
  filter_upwards [A.first.local_eq _ hv,A.second.local_eq _ hv,A.third.local_eq _ hv]
    with z h₁ h₂ h₃
  exact Prod.ext h₁ (Prod.ext h₂ h₃)

lemma variation (hv : Ground t v) (ht : t ≤ L) :
    ∀ᶠ z in 𝓝 ((0:ℝ),v), ∀ u : Space,
    w.D 0 L z.1 (fderiv ℝ A.field z (0,PlaneWeight.H t z.1 u)) =
      z.1^(V.δ w i) • fderiv ℝ (C.vector i) (w.D t L z.1 z.2) (w.D 0 L z.1 u) := by
  have ht' := (w.zoom_an t L (0,v)).continuousAt.tendsto
  rw [w.zoom_zero (w.ypos.trans_le A.basic) hv] at ht'
  filter_upwards [(A.analytic hv).eventually_analyticAt,
    (A.equation hv).eventually_nhds,ht'.eventually (C.vector_an i).eventually_analyticAt]
      with z ha he hc u
  have hh : HasFDerivAt (fun y => (z.1,y))
      ((0 : Space →L[ℝ] ℝ).prod (.id ℝ Space)) z.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have heq : (fun y => w.D 0 L z.1 (A.field (z.1,y))) =ᶠ[𝓝 z.2]
      fun y => z.1^(V.δ w i) • C.vector i (w.D t L z.1 y) := hh.continuousAt.eventually he
  change AnalyticAt ℝ (C.vector i) (w.D t L z.1 z.2) at hc
  have he' := (((w.D 0 L z.1).hasFDerivAt.comp _ (ha.differentiableAt.hasFDerivAt.comp _ hh)).congr_of_eventuallyEq heq.symm).unique
    ((hc.differentiableAt.hasFDerivAt.comp _ (w.D t L z.1).hasFDerivAt).const_smul (z.1^(V.δ w i)))
  conv_rhs => rw [← w.D_comp ht z.1 u]
  exact DFunLike.congr_fun he' (PlaneWeight.H t z.1 u)

lemma d_limit (hv : Ground t v) (u : Space) :
    fderiv ℝ A.limit v u = fderiv ℝ A.field (0,v) (0,u) := by
  exact DFunLike.congr_fun (((A.analytic hv).differentiableAt.hasFDerivAt.comp
    (f := fun x => (0,x)) _ ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).fderiv) _

end Model
end Lens
end FastSector

end STLC3
