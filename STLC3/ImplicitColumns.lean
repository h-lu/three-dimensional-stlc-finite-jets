/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowProject
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Coupled
open Tame Tame.Radius MonotoneChart Turn ArcFlow
variable {m n k l j : ℕ} {F : Frame} {X : System m} {u v : Input m}
    {x y z e r q : State} {V W : Field} {a b d c s t : ℝ}
    {Q R U : ℝ → State} {f g h p : ℝ → ℝ} {N : ℝ → Axis}

variable {S : Ground F}

variable {B : Leg S X u} {D : Leg S X v}

variable {p₀ p₁ p₂ p₃ : State} {w : Space}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A A₁ A₂ A₃ : E × Space → State}

/-- The coefficient columns depend on both the parameter and the
unknown. The right side vanishes identically at parameter zero. -/
theorem implicit_columns (h₁ : AnalyticAt ℝ A₁ 0) (h₂ : AnalyticAt ℝ A₂ 0)
    (h₃ : AnalyticAt ℝ A₃ 0) (h : AnalyticAt ℝ A 0)
    (hn : vol F (A₁ 0) (A₂ 0) (A₃ 0) ≠ 0) (hz : ∀ w, A (0,w) = 0) :
    ∃ g : E → Space, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      ∀ᶠ t in 𝓝 (0:E),
        combine (A₁ (t,g t)) (A₂ (t,g t)) (A₃ (t,g t)) (g t) = A (t,g t) ∧
        (A (t,0) = 0 → g t = 0) := by
  let f := fun z : E × Space => z.2-project F (A₁ z) (A₂ z) (A₃ z) (A z)
  have hf : AnalyticAt ℝ f 0 := (analytic_snd _).fun_sub (project_an h₁ h₂ h₃ h hn)
  have h₀ : ∀ᶠ y in 𝓝 0, f (0,y) = y := Eventually.of_forall fun y =>
    by simp [f,hz,project_zero]
  obtain ⟨G,hG,hG₀,hi,hr⟩ := implicit_id hf h₀
  let g := fun t => G (t,0)
  have hg : AnalyticAt ℝ g 0 := hG.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hg₀ : g 0 = 0 := hG₀
  have ht : Tendsto (fun x : E => (x,(0:Space))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hh : Tendsto (fun x => (x,g x)) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds (by simpa only [hg₀] using hg.continuousAt.tendsto)
  refine ⟨g,hg,hg₀,?_⟩
  filter_upwards [ht.eventually hi,ht.eventually hr,hh.eventually
    ((vol_an F h₁ h₂ h₃).continuousAt.eventually_ne hn)] with t he hr' hh'
  change g t - project F _ _ _ _ = 0 at he
  constructor
  · exact (congrArg (combine _ _ _) (sub_eq_zero.mp he)).trans (solve hh' _)
  intro ht
  change G (t,f (t,0)) = 0 at hr'
  simpa [f,ht,project_zero,g] using hr'

end Coupled
end STLC3
