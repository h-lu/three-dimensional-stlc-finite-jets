/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TubeShift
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

abbrev Params := Pair × Space

def args (z : Params) : Box := (z.1.1,z.1.2,z.2.2.2,z.2.2.1)

lemma args_an : AnalyticAt ℝ args 0 :=
  ((analytic_fst _).comp (analytic_fst _)).prod
  (((analytic_snd _).comp (analytic_fst _)).prod
  ((((analytic_snd _).comp ((analytic_snd _).comp (analytic_snd _)))).prod
    ((analytic_fst _).comp ((analytic_snd _).comp (analytic_snd _)))))

def delta (z : Params) := z.1.1^(B.l-S.n)*z.2.1
def ratio₀ (z : Params) := G.ratio (pair (args z))
def rel (z : Params) := G.ratio₀ z + delta (B := B) z
def step (z : Params) : Space := (z.1.1,G.rel z-1,G.ratio₀ z-1)
def J (z : Params) := G.chord (G.step z)

lemma ratio₀_an : AnalyticAt ℝ G.ratio₀ 0 :=
  G.ratio_an.comp_of_eq (pair_an.comp_of_eq args_an rfl) rfl
lemma ratio₀_one : G.ratio₀ 0 = 1 := G.ratio_one
lemma rel_an : AnalyticAt ℝ G.rel 0 :=
  G.ratio₀_an.fun_add ((((analytic_fst _).comp (analytic_fst _)).fun_pow _).fun_mul
    ((analytic_fst _).comp (analytic_snd _)))
lemma rel_one : G.rel 0 = 1 := by simp [rel,G.ratio₀_one,delta]
lemma step_an : AnalyticAt ℝ G.step 0 :=
  ((analytic_fst _).comp (analytic_fst _)).prod
    ((G.rel_an.fun_sub analyticAt_const).prod (G.ratio₀_an.fun_sub analyticAt_const))
lemma step_zero : G.step 0 = 0 := by simp [step,G.rel_one,G.ratio₀_one]
lemma J_an : AnalyticAt ℝ G.J 0 := G.chord_an.comp_of_eq G.step_an G.step_zero
lemma J_zero : G.J 0 = S.axis := by rw [J,G.step_zero,G.chord_zero]

lemma chord_eq : ∀ᶠ z in 𝓝 (0:Params),
    S.Q (z.1.1*G.rel z) - S.Q (G.clock.run (pair (args z))) =
      z.1.1^B.l • z.2.1 • G.J z := by
  have ht : Tendsto G.step (𝓝 0) (𝓝 0) := by
    simpa [G.step_zero] using G.step_an.continuousAt.tendsto
  filter_upwards [ht.eventually G.compare,(pair_an.comp_of_eq args_an rfl).continuousAt.eventually
    G.position] with z h₁ h₂
  change G.clock.run (pair (args z)) = z.1.1*G.ratio₀ z at h₂
  change S.Q (z.1.1*(1+(G.rel z-1))) - S.Q (z.1.1*(1+(G.ratio₀ z-1))) =
    (z.1.1^S.n*((G.rel z-1)-(G.ratio₀ z-1))) • G.J z at h₁
  rw [add_sub_cancel,add_sub_cancel,sub_sub_sub_cancel_right] at h₁
  rw [h₂,h₁,rel,add_sub_cancel_left,delta,← mul_assoc,← pow_add,
    Nat.add_sub_of_le (B.full_order.trans B.order),smul_smul]

end Tube
end Coupled
end STLC3
