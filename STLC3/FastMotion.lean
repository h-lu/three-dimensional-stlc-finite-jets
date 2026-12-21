/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BoxArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport.FlowWord
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip SecondOrder
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {e b : κ}
    {o : κ → Option ℕ} {i j a : Fin n} {u v : ℝ → ℝ}
    {w : ℝ} {L : Axis} {R S M H : Value tiny} {W : Field}

section Readings
variable (G : FlowWord κ n) (i : Fin n) (u : ℝ → ℝ)

def coordAt (L : Axis) := along tiny (L ∘ G.q i u)
def columnAt (L : Axis) := along tiny (L ∘ G.J i u)
def dualAt (v : State) := along tiny (fun s => G.p i u s v)
def fieldAt (L : Axis) (W : Field) := along tiny (L ∘ G.value i u W)

def x := G.coordAt i u G.F.X₁
def y := G.coordAt i u G.F.Y₁
def z := G.coordAt i u G.F.Z
def jx := G.columnAt i u G.F.X₁
def jy := G.columnAt i u G.F.Y₁
def jz := G.columnAt i u G.F.Z
def px := G.dualAt i u G.F.ex
def py := G.dualAt i u G.F.ey
def pz := G.dualAt i u G.F.ez

def vx (b : κ) := G.fieldAt i u G.F.X₁ (G.Y b)
def vy (b : κ) := G.fieldAt i u G.F.Y₁ (G.Y b)
def vz (b : κ) := G.fieldAt i u G.F.Z (G.Y b)
def sweep := G.det i u (G.Y (G.l i))
def duration := along tiny (G.A i).τ

lemma sweep_eq : G.sweep i u = G.jx i u * G.vy i u (G.l i) -
    G.jy i u * G.vx i u (G.l i) := rfl

lemma pay_eq (b : κ) : G.pay i u (G.Y b) =
    G.vx i u b * G.px i u + G.vy i u b * G.py i u + G.vz i u b * G.pz i u :=
  along_eq.mpr (Eventually.of_forall fun _ => G.F.row_eq _ _)

end Readings

/-- Transverse orders use the signed flow time on the reference axis. -/
def Order (F : Frame) (W : Field) (k : Option ℕ) : Prop :=
  match k with
  | none => ∀ᶠ t in 𝓝 (0:ℝ), F.Y₁ (W (t • F.ex)) = 0 ∧ F.Z (W (t • F.ex)) = 0
  | some d => ∃ c h : ℝ, c ≠ 0 ∧ Leading d (fun t : ℝ => F.Y₁ (W (t • F.ex))) c ∧
      Leading d (fun t : ℝ => F.Z (W (t • F.ex))) h

/-- Data inside a fast sector, without imposing a comparison of the two
spatial scales or choosing time units. -/
structure Fast (G : FlowWord κ n) (e : κ) (o : κ → Option ℕ) : Prop where
  field : ∀ b, AnalyticAt ℝ (G.Y b) 0
  axis : G.Y e =ᶠ[𝓝 0] (fun _ => G.F.ex)
  axis_order : o e = none
  order : ∀ b, Order G.F (G.Y b) (o b)
  speed : ∀ b, G.Y b 0 ≠ 0 → G.F.X₁ (G.Y b 0) ≠ 0
  state : ∀ i w, w ∈ Icc (0:ℝ) 1 → AnalyticAt ℝ (G.A i).q (0,w)
  zero : ∀ i w, w ∈ Icc (0:ℝ) 1 → (G.A i).q (0,w) = 0
  dual : ∀ i w, w ∈ Icc (0:ℝ) 1 → AnalyticAt ℝ (G.A i).p (0,w)
  vertical : ∀ i w, w ∈ Icc (0:ℝ) 1 → (G.A i).p (0,w) G.F.ez = 1
  time : ∀ i, AnalyticAt ℝ (G.A i).τ 0
  short : ∀ i, (G.A i).τ 0 = 0
  positive : ∀ i, ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < (G.A i).τ s
  solves : ∀ i, ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ w ∈ Icc (0:ℝ) 1,
    (G.A i).Solves (G.Y (G.l i)) (s,w)
  linked : ∀ i j : Fin n, i.val+1 = j.val → ∀ᶠ s in 𝓝[>] (0:ℝ),
    (G.A i).q (s,1) = (G.A j).q (s,0) ∧ (G.A i).p (s,1) = (G.A j).p (s,0)
  occurs : Function.Surjective G.l
  price : 0 < G.charge
  known : one.known G.ξ
  cost : ∀ i u, Inside u → G.pay i u (G.Y (G.l i)) ≲ₐ G.charge
  tangent : ∀ i u, Inside u → G.pJ i u ≲ₐ G.charge
  common : ∃ ε : ℝ, ∀ i u, Inside u → 0 < scalar tiny ε * G.sweep i u
  sector : ∀ i u, Inside u → G.x i u ≠ 0 ∧ G.y i u ≠ 0 ∧ mag tiny (G.q i u) ≲ₐ G.x i u
  crossing : ∀ i u, Inside u → G.x i u * G.charge ≲ₐ G.sweep i u
  area : ∀ i u, Inside u → G.Y (G.l i) 0 ≠ 0 →
    |G.y i u| + |G.x i u * AxisChoice.size (o (G.l i)) (G.x i u)| ≲ₐ G.sweep i u
  height : ∀ i u, Inside u → G.l i = e → ∃ δ : Value tiny, δ ≪ₐ G.charge ∧
    G.z i u ≲ₐ |G.y i u| + |δ|

end Transport.FlowWord

end STLC3
