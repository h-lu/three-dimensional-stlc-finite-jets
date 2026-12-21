/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialTarget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family.MatchEnd
open Tame.Preparation MonotoneChart FastSector.PolynomialFlow FastSector.Spot.Extension

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma root {f : E × ℝ → ℝ} (h : AnalyticAt ℝ f 0)
    (he : ∀ᶠ r in 𝓝 0, f (0,r) = r) :
    ∃ g : E → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, f (x,g x) = 0) ∧
      ∀ᶠ x in 𝓝 (0:E × ℝ), f x = 0 → g x.1 = x.2 := by
  obtain ⟨G,hG,hz,ha,hb⟩ := implicit_id h he
  have hk : AnalyticAt ℝ (fun x : E => (x,(0:ℝ))) 0 :=
    analyticAt_id.prod analyticAt_const
  refine ⟨fun x => G (x,0),hG.comp_of_eq hk rfl,hz,hk.continuousAt.eventually ha,?_⟩
  filter_upwards [hb] with x hx he'
  rwa [he'] at hx

abbrev Free := ℝ × ℝ
abbrev Cost := Free × ℝ
abbrev Last := Cost × ℝ
abbrev Radial := Last × ℝ

def knobs (p : Radial) : Ends := ((p.1.1.1.1,p.1.1.1.2,p.2),p.1.2)
def displacement (p : Radial) : ℝ × ℝ := (p.1.1.1.1,p.1.1.2)

lemma knobs_an : AnalyticAt ℝ knobs 0 := by
  have h₁ := analytic_fst (0:Radial)
  have h₂ := (analytic_fst _).comp h₁
  have h₃ := (analytic_fst _).comp h₂
  exact (((analytic_fst _).comp h₃).prod
    (((analytic_snd _).comp h₃).prod (analytic_snd _))).prod ((analytic_snd _).comp h₁)

lemma displacement_an : AnalyticAt ℝ displacement 0 := by
  have h := (analytic_fst _).comp (analytic_fst (0:Radial))
  exact ((analytic_fst _).comp ((analytic_fst _).comp h)).prod ((analytic_snd _).comp h)

structure Form (G : Radial → Space) (Y : ℝ) (Z : Knobs → ℝ) : Prop where
  smooth : AnalyticAt ℝ G 0
  positive : 0 < Y
  zero : Z 0 = 0
  base : ∀ᶠ s in tiny, G ((((s,0),0),0),0) = 0
  point : ∀ᶠ p in 𝓝 (0:Space × ℝ),
    let q := G (((((0:ℝ),p.1.1),p.1.2.1),p.1.2.2),p.2)
    q.1 = p.2 ∧ (p.2 = 0 →
      q.2 = (Y*(p.1.1+p.1.2.2),Z (p.1.1,p.1.2.2)-p.1.2.1))

end Hierarchy.Family.MatchEnd

end STLC3
