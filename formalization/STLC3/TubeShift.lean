/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowTube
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

abbrev Box := ℝ × Space

def pair (z : Box) : Pair := (z.2.2.2,z.1)

lemma pair_an : AnalyticAt ℝ pair 0 :=
  (((analytic_snd _).comp ((analytic_snd _).comp (analytic_snd _)))).prod (analytic_fst _)

def input (z : Box) := (z.2.2.2,G.base z.1 z.2,S.Q z.1)

lemma input_an : AnalyticAt ℝ G.input 0 :=
  (((analytic_snd _).comp ((analytic_snd _).comp (analytic_snd _)))).prod (G.base_an.prod
    (S.arc.comp_of_eq (analytic_fst _) rfl))

lemma input_zero : G.input 0 = 0 := Prod.ext rfl (Prod.ext G.base_zero S.zero)

def L (z : Box) := G.change (G.input z)
def H (z : Box) := G.gap (pair z)
def shift (z : Box) := z.2.1 • G.L z G.j + z.2.2.1 • G.L z (F.point 0 1) + z.2.2.2 • G.H z

lemma L_an : AnalyticAt ℝ G.L 0 := G.change_an.comp_of_eq G.input_an G.input_zero
lemma L_id : G.L 0 = ContinuousLinearMap.id ℝ State := by rw [L,G.input_zero,G.change_id]
lemma H_an : AnalyticAt ℝ G.H 0 := G.gap_an.comp_of_eq pair_an rfl
lemma H_zero : G.H 0 = B.r := G.gap_zero

lemma shift_zero : G.shift 0 = 0 := by simp [shift]

lemma shift_an : AnalyticAt ℝ G.shift 0 :=
  ((((analytic_fst _).comp (analytic_snd _)).fun_smul
    (analytic_eval G.L_an analyticAt_const)).fun_add
    (((analytic_fst _).comp ((analytic_snd _).comp (analytic_snd _))).fun_smul
      (analytic_eval G.L_an analyticAt_const))).fun_add
    (((analytic_snd _).comp ((analytic_snd _).comp (analytic_snd _))).fun_smul G.H_an)

/-- The full flow box stays at the residual scale from the arc,
including directions in which the two speed orders differ. -/
lemma distance : ∀ᶠ z in 𝓝 (0:Box),
    G.map z.1 z.2 - S.Q (G.clock.run (pair z)) = z.1^B.l • G.shift z := by
  have ht : Tendsto G.input (𝓝 0) (𝓝 0) := by
    simpa [G.input_zero] using G.input_an.continuousAt.tendsto
  filter_upwards [ht.eventually G.vary,pair_an.continuousAt.eventually G.follow]
    with z h₁ h₂
  change G.map z.1 z.2 - X.evolve B.cube z.2.2.2 (S.Q z.1) =
    G.L z (G.base z.1 z.2-S.Q z.1) at h₁
  change X.evolve B.cube z.2.2.2 (S.Q z.1) - S.Q (G.clock.run (pair z)) =
    (z.2.2.2*z.1^B.l) • G.H z at h₂
  rw [← sub_add_sub_cancel _ (X.evolve B.cube z.2.2.2 (S.Q z.1)),h₁,h₂,
    base,add_sub_cancel_left,map_smul,map_add,map_smul,map_smul,shift]
  module

end Tube
end Coupled
end STLC3
