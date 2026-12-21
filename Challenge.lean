/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Theorem 1.2 of *Reachable balls and finite jets ... in dimension three*

The definitions here do not depend on the existence, regularity or comparison
theory of the local flows. In particular reachability is defined by actual paths.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Metric
namespace STLC3

abbrev State := EuclideanSpace ℝ (Fin 3)
abbrev Field := State → State
abbrev Input (m : ℕ) := Fin m → ℝ
abbrev Control (m : ℕ) := ℝ → Input m

/-- Representatives of real analytic field germs. No conditions away from zero. -/
structure System (m : ℕ) where
  drift : Field
  input : Fin m → Field
  drift_analytic : AnalyticAt ℝ drift 0
  input_analytic : ∀ j, AnalyticAt ℝ (input j) 0

variable {m : ℕ}

def InCube (v : Input m) : Prop := ∀ j, |v j| ≤ 1

/-- On the actual time interval, Lebesgue measurable with values in the closed cube.
The values outside the interval are immaterial. -/
def Admissible (u : Control m) (τ : ℝ) : Prop :=
  AEMeasurable u (volume.restrict (Icc 0 τ)) ∧ ∀ t ∈ Icc 0 τ, InCube (u t)

namespace System

def velocity (X : System m) (v : Input m) (q : State) : State :=
  X.drift q + ∑ j, v j • X.input j q

/-- The initial point is a parameter so that the same definition applies to a flow
starting at any nearby state. The time endpoints are null sets. -/
structure Solves (X : System m) (u : Control m) (a : State) (τ : ℝ) (q : ℝ → State) : Prop where
  initial : q 0 = a
  ac : AbsolutelyContinuousOnInterval q 0 τ
  equation : ∀ᵐ t ∂volume.restrict (Icc 0 τ), HasDerivAt q (X.velocity (u t) (q t)) t

/-- Definition 1.1. No closure or convexification of endpoints. -/
def reachable (X : System m) (T : ℝ) : Set State :=
  {x | ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ T ∧ ∃ (u : Control m) (q : ℝ → State),
    Admissible u τ ∧ X.Solves u 0 τ q ∧ q τ = x}

def STLC (X : System m) : Prop :=
  ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, 0 < T → T < T₀ → (0 : State) ∈ interior (X.reachable T)

/-- (1.2), using the entire multilinear derivative at each order, including order 0. -/
def SameJet (X Y : System m) (N : ℕ) : Prop :=
  ∀ n : ℕ, n ≤ N →
    iteratedFDeriv ℝ n Y.drift 0 = iteratedFDeriv ℝ n X.drift 0 ∧
    ∀ j, iteratedFDeriv ℝ n (Y.input j) 0 = iteratedFDeriv ℝ n (X.input j) 0

/-- (1.3). The norm is Euclidean and the exponent is real. -/
def PowerBall (X : System m) : Prop :=
  ∃ c p T₀ : ℝ, 0 < c ∧ 0 < p ∧ 0 < T₀ ∧
    ∀ T : ℝ, 0 < T → T < T₀ → ball (0 : State) (c * T ^ p) ⊆ X.reachable T

/-- (1.4). In particular Y is allowed a threshold depending on Y. -/
def JetPersistence (X : System m) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ Y : System m, X.SameJet Y N → Y.STLC

end System

/-- The exact target, kept separate from any proof. -/
def Theorem_1_2 : Prop :=
  ∀ (m : ℕ) (X : System m), X.drift 0 = 0 → X.STLC → X.PowerBall ∧ X.JetPersistence

/-- Theorem 1.2, including the whole reachable-ball lower bound and finite-jet persistence. -/
theorem palomar_theorem_1_2 : Theorem_1_2 := by
  sorry

end STLC3
