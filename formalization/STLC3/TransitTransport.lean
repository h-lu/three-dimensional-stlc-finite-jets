/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TransitPush
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

variable {L : Axis}

namespace Transit
variable (D : Transit X L i)

include D in
lemma regular : AnalyticAt ℝ (eastField X L i) 0 :=
  unit_analytic (X.velocity_analytic _) D.moves

lemma variational :
    ∀ᶠ z in 𝓝 0, ∀ v : State, fderiv ℝ (fderiv ℝ D.flow) z (0,1) (v,0) =
      fderiv ℝ (eastField X L i) (D.flow z) (D.push z v) := by
  filter_upwards [D.analytic_flow.eventually_analyticAt,D.push_time.eventually_nhds,
    D.tends.eventually D.regular.eventually_analyticAt] with z hf he hv v
  have hs := ((hf.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)).eq (0,1) (v,0)
  rw [hs]
  have h₁ := hf.fderiv.differentiableAt.hasFDerivAt.clm_apply
    (hasFDerivAt_const ((0,1):Param) z)
  have h₂ := hv.differentiableAt.hasFDerivAt.comp z hf.differentiableAt.hasFDerivAt
  have hh := DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq he)) (v,0)
  simpa [push_eq] using hh

/-- Transport the field at the orbit point back to the initial state. -/
def drag (V : Field) (z : Param) := D.push (D.back z) (V (D.flow z))

lemma drag_analytic (hv : AnalyticAt ℝ V 0) : AnalyticAt ℝ (D.drag V) 0 := by
  have h₁ : AnalyticAt ℝ (fderiv ℝ D.flow) (D.back 0) := by
    rw [back_zero]
    exact D.analytic_flow.fderiv
  have h₂ : AnalyticAt ℝ V (D.flow 0) := by rw [origin]; exact hv
  change AnalyticAt ℝ (fun z => fderiv ℝ D.flow (D.back z) (V (D.flow z),0)) 0
  exact analytic_eval (h₁.comp D.back_analytic) ((h₂.comp D.analytic_flow).prod analyticAt_const)

lemma drag_zero (V : Field) : ∀ᶠ q in 𝓝 0, D.drag V (q,0) = V q := by
  filter_upwards [D.push_zero,D.flow_zero] with q he hh
  simp [drag,back,hh,he]

lemma drag_axis (he : ∀ᶠ q in 𝓝 0, L (V q) = 0) :
    ∀ᶠ z in 𝓝 0, L (D.drag V z) = 0 := by
  filter_upwards [D.back_limit.eventually D.push_axis,D.tends.eventually he] with z hz ht
  rw [drag,hz,ht]

lemma push_drag (V : Field) :
    ∀ᶠ z in 𝓝 0, D.push z (D.drag V z) = V (D.flow z) :=
  D.back_push.mono fun _ h => h _

lemma transport (hv : AnalyticAt ℝ V 0) :
    ∀ᶠ z in 𝓝 (0:Param), D.push z (deriv (fun s => D.drag V (z.1,s)) z.2) =
      lie (eastField X L i) V (D.flow z) := by
  filter_upwards [(D.push_drag V).eventually_nhds,D.variational,D.along,
    D.analytic_flow.eventually_analyticAt,(D.drag_analytic hv).eventually_analyticAt,
    D.tends.eventually hv.eventually_analyticAt] with z he hs hd hf ha hq
  have ht : HasDerivAt (fun s => (z.1,s)) (0,1) z.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have h₁ := hf.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun s => (z.1,s))
    z.2 ht
  have h₂ := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun s => (z.1,s)) z.2 ht
  have h₃ := h₁.clm_apply (h₂.prodMk (hasDerivAt_const z.2 (0:ℝ)))
  have h₄ := hq.differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f := fun s => D.flow (z.1,s)) z.2 hd
  have hh := h₃.unique (h₄.congr_of_eventuallyEq (ht.continuousAt.tendsto.eventually he))
  change fderiv ℝ (fderiv ℝ D.flow) z (0,1) (D.drag V z,0) +
    D.push z (fderiv ℝ (D.drag V) z (0,1)) =
      fderiv ℝ V (D.flow z) (eastField X L i (D.flow z)) at hh
  rw [hs,he.self_of_nhds] at hh
  change D.push z (deriv (D.drag V ∘ fun s => (z.1,s)) z.2) = _
  rw [h₂.deriv,lie]
  exact eq_sub_of_add_eq' hh


end Transit

end Cut
end System
end STLC3
