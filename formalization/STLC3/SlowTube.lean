/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowChord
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


abbrev Operator := State →L[ℝ] State

/-- A moving two-scale flow box. The plane of initial conditions
passes through the arc at its centre. -/
structure Tube (B : Leg S X u) where
  j : State
  apart : Apart F B.e j
  clock : Clock B.a
  ratio : Pair → ℝ
  ratio_an : AnalyticAt ℝ ratio 0
  ratio_one : ratio 0 = 1
  position : ∀ᶠ z in 𝓝 (0:Pair), clock.run z = z.2*ratio z
  gap : Pair → State
  gap_an : AnalyticAt ℝ gap 0
  gap_zero : gap 0 = B.r
  follow : ∀ᶠ z in 𝓝 (0:Pair), X.evolve B.cube z.1 (S.Q z.2) - S.Q (clock.run z) =
    (z.1*z.2^B.l) • gap z
  change : ℝ × State × State → Operator
  change_an : AnalyticAt ℝ change 0
  change_id : change 0 = ContinuousLinearMap.id ℝ State
  vary : ∀ᶠ p in 𝓝 (0:ℝ × State × State),
    X.evolve B.cube p.1 p.2.1 - X.evolve B.cube p.1 p.2.2 = change p (p.2.1-p.2.2)
  chord : Space → State
  chord_an : AnalyticAt ℝ chord 0
  chord_zero : chord 0 = S.axis
  compare : ∀ᶠ z in 𝓝 (0:Space), S.Q (z.1*(1+z.2.1))-S.Q (z.1*(1+z.2.2)) =
    (z.1^S.n*(z.2.1-z.2.2)) • chord z

lemma tube (B : Leg S X u) : Nonempty (Tube B) := by
  obtain ⟨j,hj⟩ := apart_exists B.moving
  obtain ⟨C⟩ := clock_exists F B.regular
  obtain ⟨R,hR,h₁,h₂⟩ := C.factor
  obtain ⟨H,hH,h₃,h₄⟩ := C.compare S.arc S.zero B.cube B.lead
  obtain ⟨L,hL,h₅,h₆⟩ := factor_state (X.evolve_analytic B.cube)
  obtain ⟨J,hJ,h₇,h₈⟩ := S.chord
  have hd : HasFDerivAt (X.evolve B.cube 0) (ContinuousLinearMap.id ℝ State) 0 :=
    (hasFDerivAt_id _).congr_of_eventuallyEq (X.evolve_zero_time.mono fun _ h => h _)
  exact ⟨⟨j,hj,C,R,hR,h₁,h₂,H,hH,h₃,h₄,L,hL,h₅.trans hd.fderiv,h₆,J,hJ,h₇,h₈⟩⟩

namespace Tube
variable (G : Tube B)

def base (s : ℝ) (w : Space) :=
  S.Q s + s^B.l • (w.1 • G.j + w.2.1 • F.point 0 1)

def map (s : ℝ) (w : Space) := X.evolve B.cube w.2.2 (G.base s w)

lemma base_zero : G.base 0 0 = 0 := by simp [base,S.zero]
lemma map_zero : G.map 0 0 = 0 := by simp [map,G.base_zero]

lemma base_an : AnalyticAt ℝ (Function.uncurry G.base) 0 :=
  (S.arc.comp_of_eq (analytic_fst _) rfl).fun_add (((analytic_fst _).fun_pow _).fun_smul
    ((((analytic_fst _).comp (analytic_snd _)).fun_smul analyticAt_const).fun_add
    (((analytic_fst _).comp ((analytic_snd _).comp (analytic_snd _))).fun_smul analyticAt_const)))

lemma map_an : AnalyticAt ℝ (Function.uncurry G.map) 0 :=
  X.evolve_comp_analytic B.cube ((analytic_snd _).comp ((analytic_snd _).comp (analytic_snd _)))
    G.base_an rfl G.base_zero

end Tube
end Coupled
end STLC3
