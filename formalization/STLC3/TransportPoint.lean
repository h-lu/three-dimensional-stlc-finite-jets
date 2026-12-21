/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Orbit
public import STLC3.BracketScale
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
abbrev Matrix := State →L[ℝ] State
abbrev Hess := State →L[ℝ] Matrix

/-- First jet of a vector field in the frozen coordinates. -/
structure Jet where
  v : State
  D : Matrix

def jet (V : Field) (x : State) : Jet := ⟨V x, fderiv ℝ V x⟩

def bracket (V W : Jet) := W.D V.v - V.D W.v

/-- Reference field, parameter tangent and dual data at one point.
The row dp is the parameter derivative of p. -/
structure Point where
  E : Jet
  J : State
  e : State
  p : Axis
  dp : Axis
  π : Axis
  ψ : Axis

namespace Point
variable {A : Point} {V W K : Jet} {x : State} {r u w : ℝ}


def a (A : Point) (V : Jet) := A.π V.v
def b (A : Point) (V : Jet) := A.ψ V.v
def val (A : Point) (V : Jet) := A.p V.v
def change (A : Point) (V : Jet) := A.dp V.v + A.p (V.D A.J)
def P (A : Point) := A.val A.E
def z (A : Point) := A.p A.e
def θ (A : Point) := A.P/A.z
def U (A : Point) := A.E.v - A.θ • A.e
def γ (A : Point) (V : Jet) := (A.val V-A.b V*A.p A.J)/A.z
def c (A : Point) (V : Jet) := A.γ V - A.a V*A.θ

def ell (A : Point) (V : Jet) : Axis :=
  A.p.comp V.D - A.a V • A.p.comp A.E.D + A.b V • A.dp

def G (A : Point) (V : Jet) := A.ell V A.U
def S (A : Point) (V : Jet) := A.G V / A.a V
def pair (A : Point) (V W : Jet) := A.p (bracket V W)
def F (A : Point) (V : Jet) := A.pair A.E V

structure Valid (A : Point) : Prop where
  nz : A.z ≠ 0
  left : A.π A.E.v = 1
  right : A.ψ A.E.v = 0
  leftJ : A.π A.J = 0
  rightJ : A.ψ A.J = 1
  leftZ : A.π A.e = 0
  rightZ : A.ψ A.e = 0
  separate : ∀ y, A.π y = 0 → A.ψ y = 0 → A.p y = 0 → y = 0

lemma ell_apply (A : Point) (V : Jet) (x : State) :
    A.ell V x = A.p (V.D x) - A.a V*A.p (A.E.D x) + A.b V*A.dp x := by
  simp [ell]

lemma val_split (A : Point) (V : Jet) :
    A.c V = (A.val V - A.a V*A.P - A.b V*A.p A.J)/A.z := by
  unfold c γ θ
  ring

lemma ell_ref (A : Point) (ha : A.Valid) : A.ell A.E = 0 := by
  simp [ell,a,b,ha.left,ha.right]

lemma pair_self (A : Point) (V : Jet) : A.pair V V = 0 := by simp [pair,bracket]

lemma ref_zero (A : Point) : A.F A.E = 0 := A.pair_self A.E

lemma G_eq (A : Point) (ha : A.a V ≠ 0) : A.G V = A.a V*A.S V := by
  rw [S,mul_div_cancel₀ _ ha]

namespace Valid
variable (h : A.Valid)
include h

lemma annihilate : A.p A.U = 0 := by
  rw [U,map_sub,map_smul,smul_eq_mul]
  change A.P - A.θ*A.z = 0
  rw [θ,div_mul_cancel₀ _ h.nz,sub_self]

lemma decomp (V : Jet) : V.v = A.a V • A.E.v + A.b V • A.J + A.c V • A.e := by
  apply sub_eq_zero.mp
  apply h.separate
  · simp [map_smul,a,h.left,h.leftJ,h.leftZ]
  · simp [map_smul,b,h.right,h.rightJ,h.rightZ]
  simp only [map_sub,map_add,map_smul,smul_eq_mul]
  change A.val V - (A.a V*A.P + A.b V*A.p A.J + A.c V*A.z) = 0
  rw [val_split,div_mul_cancel₀ _ h.nz]
  ring

lemma tangent (V : Jet) : V.v = A.a V • A.U + A.b V • A.J + A.γ V • A.e := by
  conv_lhs => rw [h.decomp V]
  unfold U c
  module

lemma eval (L : Axis) (V : Jet) :
    L V.v = A.a V * L A.E.v + A.b V * L A.J + A.c V * L A.e := by
  conv_lhs => rw [h.decomp V]
  simp only [map_add,map_smul,smul_eq_mul]

lemma eval_tangent (L : Axis) (V : Jet) :
    L V.v = A.a V * L A.U + A.b V * L A.J + A.γ V * L A.e := by
  conv_lhs => rw [h.tangent V]
  simp only [map_add,map_smul,smul_eq_mul]

lemma evalD (L : Axis) (D : Matrix) (V : Jet) :
    L (D V.v) = A.a V * L (D A.E.v) + A.b V * L (D A.J) + A.c V * L (D A.e) :=
  h.eval (L.comp D) V

lemma general (L : Axis) (x : State) :
    L x = A.π x * L A.U + A.ψ x * L A.J + ((A.p x-A.ψ x*A.p A.J)/A.z)* L A.e :=
  h.eval_tangent L ⟨x,0⟩

end Valid
end Point
end Transport
end STLC3
