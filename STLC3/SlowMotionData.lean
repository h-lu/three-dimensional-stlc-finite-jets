/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DeviationRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame.Preparation Tame.OnStrip SecondOrder

open Tame Tame.Radius

/-- The unscaled sheets in a single price group, before choosing a
reference letter. -/
structure FlowWord (κ : Type) (n : ℕ) where
  A : Fin n → Sheet
  l : Fin n → κ
  Y : κ → Field
  F : Frame
  ξ : ℝ → ℝ


namespace FlowWord
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {i j a : Fin n}
    {L : Axis} {r M N : Value tiny} {u v : ℝ → ℝ} {w : ℝ} {b e : κ}
    {W V : Field}

section Values
variable (G : FlowWord κ n)

def q (i : Fin n) (u : ℝ → ℝ) (s : ℝ) := (G.A i).q (s,u s)
def p (i : Fin n) (u : ℝ → ℝ) (s : ℝ) := (G.A i).p (s,u s)
def J (i : Fin n) (u : ℝ → ℝ) (s : ℝ) := (G.A i).tangentAt (s,u s)
def value (i : Fin n) (u : ℝ → ℝ) (W : Field) (s : ℝ) := W (G.q i u s)
def pay (i : Fin n) (u : ℝ → ℝ) (W : Field) :=
  along tiny (fun s => (G.A i).payment W (s,u s))
def pJ (i : Fin n) (u : ℝ → ℝ) := along tiny (fun s => G.p i u s (G.J i u s))
def det (i : Fin n) (u : ℝ → ℝ) (W : Field) :=
  along tiny (fun s => area G.F (G.J i u s) (G.value i u W s))
def radius (a : Fin n) := mag tiny (G.q a 0)
def charge := along tiny G.ξ

end Values

/-- Data verified for a slow price group. Cost and tangent estimates
are only needed at the final endpoints. -/
structure Slow (G : FlowWord κ n) (a : Fin n) : Prop where
  field : ∀ b, AnalyticAt ℝ (G.Y b) 0
  slow : ∀ b, G.Y b 0 = 0
  state : ∀ i w, w ∈ Icc (0:ℝ) 1 → AnalyticAt ℝ (G.A i).q (0,w)
  zero : ∀ i w, w ∈ Icc (0:ℝ) 1 → (G.A i).q (0,w) = 0
  dual : ∀ i w, w ∈ Icc (0:ℝ) 1 → AnalyticAt ℝ (G.A i).p (0,w)
  vertical : ∀ i w, w ∈ Icc (0:ℝ) 1 → (G.A i).p (0,w) (G.F.point 0 1) ≠ 0
  time : ∀ i, AnalyticAt ℝ (G.A i).τ 0
  short : ∀ i, (G.A i).τ 0 = 0
  duration : ∀ i, ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < (G.A i).τ s
  solves : ∀ i, ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ w ∈ Icc (0:ℝ) 1,
    (G.A i).Solves (G.Y (G.l i)) (s,w)
  linked : ∀ i j : Fin n, i.val+1 = j.val → ∀ᶠ s in 𝓝[>] (0:ℝ),
    (G.A i).q (s,1) = (G.A j).q (s,0) ∧ (G.A i).p (s,1) = (G.A j).p (s,0)
  occurs : ∀ b, ∃ i, G.l i = b
  positive : 0 < G.charge
  known : one.known G.ξ
  cost : ∀ i, G.pay i 1 (G.Y (G.l i)) ≲ₐ G.charge
  tangent : ∀ i, G.pJ i 1 ≲ₐ G.charge
  plane : G.radius a ≲ₐ mag tiny (fun s => G.F.P (G.q a 0 s))
  common : ∃ ε : ℝ, ∀ i u, Inside u → 0 < scalar tiny ε * G.det i u (G.Y (G.l i))
  crossing : ∀ i u, Inside u →
    mag tiny (fun s => G.F.P (G.q i u s))*G.charge ≲ₐ G.det i u (G.Y (G.l i))

end FlowWord
end Transport
end STLC3
