/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Stroke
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


structure PairJet (A B : Field) (g : Displacement) : Prop where
  regular : AnalyticAt ℝ A 0
  analytic : AnalyticAt ℝ g 0
  base : ∀ᶠ q in 𝓝 0, g (q,0) = A q
  acc : ∀ᶠ q in 𝓝 0,
    (2:ℝ) • deriv (fun t => g (q,t)) 0 = fderiv ℝ A q (A q) + B q

def combine (g h : Displacement) : Displacement := fun z =>
  g z + h (evolve g z,z.2)

lemma evolve_combine (g h : Displacement) (z : State × ℝ) :
    evolve (combine g h) z = evolve h (evolve g z,z.2) := by
  simp [evolve,combine,smul_add,add_assoc]

variable {g h : Displacement}

lemma Stroke.comp_tends (hg : Stroke V g) :
    Tendsto (fun z : State × ℝ => (evolve g z,z.2)) (𝓝 0) (𝓝 0) :=
  hg.tends.prodMk_nhds continuousAt_snd.tendsto

lemma Stroke.pair (hg : Stroke V g) (hh : Stroke W h) :
    PairJet (V+W) (lie V W) (combine g h) := by
  have hf : AnalyticAt ℝ (fun z : State × ℝ => (evolve g z,z.2)) 0 :=
    hg.evolve_analytic.prod (analytic_snd _)
  have ha : AnalyticAt ℝ h (evolve g 0,(0:State × ℝ).2) := by
    rw [show evolve g 0 = 0 from evolve_zero _ _]
    exact hh.analytic
  refine ⟨hg.regular.add hh.regular,hg.analytic.fun_add
    (ha.comp (f := fun z : State × ℝ => (evolve g z,z.2)) hf),?_,?_⟩
  · filter_upwards [hg.base,hh.base] with q hq hp
    simp [combine,hq,hp]
  filter_upwards [hg.acc,hh.acc,hg.deriv_zero,Division.slice_analytic hg.analytic,
    Division.slice hh.analytic.eventually_analyticAt,hh.base.eventually_nhds,
    hg.regular.eventually_analyticAt,hh.regular.eventually_analyticAt]
    with q hg' hh' hd h₁ h₂ hb hv hw
  have hq := h₂.self_of_nhds
  have h₃ : HasFDerivAt h (fderiv ℝ h (q,0)) (evolve g (q,0),0) := by
    rw [evolve_zero]
    exact hq.differentiableAt.hasFDerivAt
  have h₄ : HasDerivAt (fun t => combine g h (q,t))
      (deriv (fun t => g (q,t)) 0 + fderiv ℝ h (q,0) (V q,1)) 0 :=
    h₁.differentiableAt.hasDerivAt.add
      (h₃.comp_hasDerivAt (f := fun t => (evolve g (q,t),t)) 0 (hd.prodMk (hasDerivAt_id' _)))
  rw [h₄.deriv,Division.split_deriv hq hb,one_smul,smul_add,hg',smul_add,hh',
    fderiv_add hv.differentiableAt hw.differentiableAt]
  simp only [Pi.add_apply,add_apply,map_add,lie]
  module

lemma lie_swap (V W : Field) : lie W V = -lie V W := by
  ext q
  simp [lie]

lemma Stroke.reverse_pair (hg : Stroke V g) (hh : Stroke W h) :
    PairJet (V+W) (-lie V W) (combine h g) := by
  rw [← lie_swap,add_comm]
  exact hh.pair hg


end Cut
end System
end STLC3
