/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TubeChord
import Mathlib.Tactic.Module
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

namespace Tube
variable (G : Tube B)

/-- A graph on a joint neighbourhood of the small parameter and
the transverse coordinate. No uniform inverse at s = 0 is needed. -/
structure Graph (G : Tube B) where
  A : Pair → ℝ
  H : Pair → ℝ
  ρ : Pair → ℝ
  time : AnalyticAt ℝ A 0
  height : AnalyticAt ℝ H 0
  ratio : AnalyticAt ℝ ρ 0
  origin : A 0 = 0
  zero : H 0 = 0
  one : ρ 0 = 1
  center : ∀ᶠ s in 𝓝 (0:ℝ), A (s,0) = 0 ∧ H (s,0) = 0
  graph : ∀ᶠ z in 𝓝 (0:Pair), G.map z.1 (z.2,H z,A z) = S.Q (z.1*ρ z)

lemma target_det : vol F S.axis (-B.r) (-(F.point 0 1)) ≠ 0 := by
  have he : vol F S.axis (-B.r) (-(F.point 0 1)) = area F S.axis B.r := by
    simp [vol,MonotoneChart.area,det]
    ring
  rw [he]
  exact B.across

lemma graph : Nonempty G.Graph := by
  let a := fun z : Params => -G.H (args z)
  let b := fun z : Params => -(G.L (args z) (F.point 0 1))
  let c := fun z : Params => z.1.2 • G.L (args z) G.j
  have ha : AnalyticAt ℝ a 0 := (G.H_an.comp_of_eq args_an rfl).fun_neg
  have hL := G.L_an.comp_of_eq args_an rfl
  have hb : AnalyticAt ℝ b 0 := (analytic_eval hL analyticAt_const).fun_neg
  have hc : AnalyticAt ℝ c 0 := ((analytic_snd _).comp (analytic_fst _)).fun_smul
    (analytic_eval hL analyticAt_const)
  have hn : vol F (G.J 0) (a 0) (b 0) ≠ 0 := by
    change vol F (G.J 0) (-G.H 0) (-(G.L 0 _)) ≠ 0
    rw [G.J_zero,G.H_zero,G.L_id]
    exact target_det
  obtain ⟨g,hg,h₀,he⟩ := implicit_columns G.J_an ha hb hc hn (by simp [c])
  let T := fun z => (z,g z)
  have ht : AnalyticAt ℝ T 0 := analyticAt_id.prod hg
  have hz : T 0 = 0 := Prod.ext rfl h₀
  have hT : Tendsto T (𝓝 0) (𝓝 0) := by simpa [hz] using ht.continuousAt.tendsto
  have hA := (analytic_fst _).comp ((analytic_snd _).comp hg)
  have hH := (analytic_snd _).comp ((analytic_snd _).comp hg)
  refine ⟨⟨_,_,_,hA,hH,G.rel_an.comp_of_eq ht hz,?_,?_,?_,?_,?_⟩⟩
  · simp [h₀]
  · simp [h₀]
  · exact (congrArg G.rel hz).trans G.rel_one
  · have h₁ : Tendsto (fun s : ℝ => (s,(0:ℝ))) (𝓝 0) (𝓝 0) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [h₁.eventually he] with s h
    simp [h.2 (by simp [c])]
  filter_upwards [he,hT.eventually G.chord_eq,hT.eventually
    (args_an.continuousAt.eventually G.distance)] with z h₁ h₂ h₃
  suffices G.map (args (T z)).1 (args (T z)).2 - S.Q (G.clock.run (pair (args (T z)))) =
      S.Q ((T z).1.1 * G.rel (T z)) - S.Q (G.clock.run (pair (args (T z)))) by
    exact sub_left_inj.mp this
  rw [h₂,h₃]
  have h₄ : G.shift (args (T z)) = (T z).2.1 • G.J (T z) := by
    have h₅ := h₁.1
    change (g z).1 • G.J (T z) + (g z).2.1 • -G.H (args (T z)) +
      (g z).2.2 • -(G.L (args (T z)) (F.point 0 1)) =
      z.2 • G.L (args (T z)) G.j at h₅
    change z.2 • G.L (args (T z)) G.j + (g z).2.2 • G.L (args (T z)) (F.point 0 1) +
      (g z).2.1 • G.H (args (T z)) = (g z).1 • G.J (T z)
    rw [← h₅]
    module
  rw [h₄]
  rfl

end Tube
end Coupled
end STLC3
