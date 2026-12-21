/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TubeGraph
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

def atArc (z : Box) := S.Q (G.clock.run (pair z))

lemma atArc_an : AnalyticAt ℝ G.atArc 0 :=
  S.arc.comp_of_eq (G.clock.analytic.comp_of_eq pair_an rfl) G.clock.zero
lemma atArc_zero : G.atArc 0 = 0 :=
  (congrArg S.Q G.clock.zero).trans S.zero

lemma remainder (v : Input m) :
    ∃ R : Box → State, AnalyticAt ℝ R 0 ∧ R 0 = 0 ∧
      ∀ᶠ z in 𝓝 (0:Box),
        X.velocity v (G.map z.1 z.2) - X.velocity v (G.atArc z) = z.1^B.l • R z := by
  obtain ⟨A,hA,_,he⟩ := Average.factor (X.velocity_analytic v)
  let J := fun z : Box => (G.map z.1 z.2,G.atArc z)
  have hj : AnalyticAt ℝ J 0 := G.map_an.prod G.atArc_an
  have hz : J 0 = 0 := Prod.ext G.map_zero G.atArc_zero
  have ht : Tendsto J (𝓝 0) (𝓝 0) := by simpa [hz] using hj.continuousAt.tendsto
  refine ⟨fun z => A (J z) (G.shift z),analytic_eval
    (hA.comp_of_eq hj hz) G.shift_an,by simp [G.shift_zero],?_⟩
  filter_upwards [G.distance,ht.eventually he] with z h h'
  change X.velocity v (G.map z.1 z.2) - X.velocity v (G.atArc z) =
    A (J z) (G.map z.1 z.2 - S.Q (G.clock.run (pair z))) at h'
  rw [h',h,map_smul]

lemma speed :
    ∃ E : Box → State, AnalyticAt ℝ E 0 ∧ E 0 = B.e ∧
      ∀ᶠ z in 𝓝 (0:Box), X.velocity u (G.map z.1 z.2) = z.1^B.k • E z := by
  obtain ⟨M,hM,h₀,h₁⟩ := G.clock.compose B.full
  obtain ⟨R,hR,h₂,h₃⟩ := G.remainder u
  refine ⟨fun z => M (pair z) + z.1^(B.l-B.k) • R z,(hM.comp_of_eq pair_an rfl).fun_add
    (((analytic_fst _).fun_pow _).fun_smul hR),?_,?_⟩
  · simp only [h₂,smul_zero,add_zero]
    exact h₀
  filter_upwards [pair_an.continuousAt.eventually h₁,h₃] with z h h'
  change X.velocity u (G.atArc z) = z.1^B.k • M (pair z) at h
  rw [smul_add,smul_smul,← pow_add,Nat.add_sub_of_le B.order,← h,← h']
  abel

theorem cancelled (ho : Ordered B D) :
    ∃ (c : Box → ℝ) (V : Box → State),
      AnalyticAt ℝ c 0 ∧ AnalyticAt ℝ V 0 ∧
      ∀ᶠ z in 𝓝 (0:Box), X.velocity v (G.map z.1 z.2) =
        c z • X.velocity u (G.map z.1 z.2) + z.1^B.l • V z := by
  obtain ⟨a,w,ha,h₀⟩ := ho.cancel
  obtain ⟨M,hM,_,h₁⟩ := G.clock.compose h₀
  obtain ⟨R,hR,_,h₂⟩ := G.remainder u
  obtain ⟨P,hP,_,h₃⟩ := G.remainder v
  let c := fun z => a (G.clock.run (pair z))
  have hc : AnalyticAt ℝ c 0 :=
    ha.comp_of_eq (G.clock.analytic.comp_of_eq pair_an rfl) G.clock.zero
  refine ⟨c,fun z => M (pair z) + P z - c z • R z,hc,
    ((hM.comp_of_eq pair_an rfl).fun_add hP).fun_sub (hc.fun_smul hR),?_⟩
  filter_upwards [pair_an.continuousAt.eventually h₁,h₂,h₃] with z h h' h''
  change X.velocity v (G.atArc z) - c z • X.velocity u (G.atArc z) =
    z.1^B.l • M (pair z) at h
  rw [smul_sub,smul_add,smul_comm _ (c z),← h,← h',← h'']
  module

end Tube
end Coupled
end STLC3
