/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TimeTaylor
import Mathlib.Tactic.Module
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


abbrev Displacement := State × ℝ → State

/-- Coefficients for a signed segment, with the linear term in time
removed from its displacement. -/
structure Stroke (V : Field) (g : Displacement) : Prop where
  regular : AnalyticAt ℝ V 0
  analytic : AnalyticAt ℝ g 0
  base : ∀ᶠ q in 𝓝 0, g (q,0) = V q
  acc : ∀ᶠ q in 𝓝 0,
    (2:ℝ) • deriv (fun t => g (q,t)) 0 = fderiv ℝ V q (V q)

def evolve (g : Displacement) (z : State × ℝ) := z.1 + z.2 • g z

theorem Transit.stroke (D : Transit X L i) :
    ∃ g : Displacement, Stroke (unit L (X.vertex i)) g ∧ D.flow =ᶠ[𝓝 0] evolve g := by
  let V := unit L (X.vertex i)
  have hv : AnalyticAt ℝ V 0 := unit_analytic (X.velocity_analytic _) D.moves
  obtain ⟨g,hg,he,hj⟩ := Division.taylor D.analytic_flow
  have ht : ∀ᶠ q in 𝓝 0, g (q,0) = V q ∧
      (2:ℝ) • deriv (fun t => g (q,t)) 0 = fderiv ℝ V q (V q) := by
    filter_upwards [hj,Division.slice D.along,D.flow_zero,hv.eventually_analyticAt]
      with q hj ha h₀ hq
    have h : HasDerivAt (fun t => D.flow (q,t)) (V q) 0 := by
      simpa only [h₀] using ha.self_of_nhds
    have hf : HasFDerivAt V (fderiv ℝ V q) (D.flow (q,0)) := by
      rw [h₀]
      exact hq.differentiableAt.hasFDerivAt
    have h₂ : HasDerivAt (deriv (fun t => D.flow (q,t))) (fderiv ℝ V q (V q)) 0 := by
      apply (hf.comp_hasDerivAt (f := fun t => D.flow (q,t)) 0 h).congr_of_eventuallyEq
      exact ha.mono fun t hh => hh.deriv
    exact ⟨hj.1.symm.trans h.deriv,hj.2.symm.trans h₂.deriv⟩
  refine ⟨g,⟨hv,hg,ht.mono fun _ h => h.1,ht.mono fun _ h => h.2⟩,?_⟩
  filter_upwards [he,(continuousAt_fst (p := (0 : State × ℝ))).tendsto.eventually D.flow_zero]
    with z hz hz₀
  rw [hz₀] at hz
  exact sub_eq_iff_eq_add'.mp hz

namespace Stroke
variable {g h : Displacement}

lemma evolve_analytic (hg : Stroke V g) : AnalyticAt ℝ (evolve g) 0 :=
  (analytic_fst _).fun_add ((analytic_snd _).fun_smul hg.analytic)

@[simp] lemma evolve_zero (g : Displacement) (q : State) : evolve g (q,0) = q := by
  simp [evolve]

lemma tends (hg : Stroke V g) : Tendsto (evolve g) (𝓝 0) (𝓝 0) := by
  simpa [evolve] using hg.evolve_analytic.continuousAt.tendsto

lemma deriv_zero (hg : Stroke V g) :
    ∀ᶠ q in 𝓝 0, HasDerivAt (fun t => evolve g (q,t)) (V q) 0 := by
  filter_upwards [Division.slice_analytic hg.analytic,hg.base] with q ha hh
  have hd := ((hasDerivAt_id' (0:ℝ)).fun_smul ha.differentiableAt.hasDerivAt).const_add q
  simpa [evolve,hh] using hd

lemma negate (hg : Stroke V g) : Stroke (-V) (fun z => -g (z.1,-z.2)) := by
  have hz : AnalyticAt ℝ (fun z : State × ℝ => (z.1,-z.2)) 0 :=
    (analytic_fst _).prod (analytic_snd _).fun_neg
  have ha : AnalyticAt ℝ g (((0:State × ℝ).1,-(0:State × ℝ).2)) := by
    simpa using (show AnalyticAt ℝ g ((0:State),0) from hg.analytic)
  refine ⟨hg.regular.neg,(ha.comp (f := fun z : State × ℝ => (z.1,-z.2)) hz).fun_neg,?_,?_⟩
  · filter_upwards [hg.base] with q hq
    simp [hq]
  filter_upwards [hg.acc,Division.slice_analytic hg.analytic] with q hh ha
  have hd : HasDerivAt (fun t => -g (q,-t)) (deriv (fun t => g (q,t)) 0) 0 := by
    have h₀ : HasDerivAt (fun t => g (q,t)) (deriv (fun t => g (q,t)) 0) (-(0:ℝ)) := by
      rw [neg_zero]
      exact ha.differentiableAt.hasDerivAt
    simpa [Function.comp_def,Pi.neg_def] using! (h₀.scomp (0:ℝ) (h := fun t => -t) (hasDerivAt_id' _).neg).neg
  simp only [hd.deriv,hh,Pi.neg_apply,fderiv_neg,map_neg,neg_apply,neg_neg]

end Stroke

end Cut
end System
end STLC3
