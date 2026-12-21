/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TransportPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport

namespace Point
variable {A : Point} {V W K : Jet} {x : State} {r u w : ℝ}


/-- Shift of the parameter derivative by r times the time derivative. -/
def move (A : Point) (V : Jet) (r : ℝ) : Point :=
  { A with
    J := A.J + r • V.v
    dp := A.dp - r • A.p.comp V.D
    π := A.π - (r*A.a V/(1+r*A.b V)) • A.ψ
    ψ := (1+r*A.b V)⁻¹ • A.ψ }

lemma move_a (A : Point) (V W : Jet) (r : ℝ) :
    (A.move V r).a W = A.a W - r*A.a V/(1+r*A.b V)*A.b W := by
  simp [move,a,b]

lemma move_b (A : Point) (V W : Jet) (r : ℝ) :
    (A.move V r).b W = A.b W / (1+r*A.b V) := by
  simp [move,b,div_eq_inv_mul]

lemma move_actual (hr : 1+r*A.b V ≠ 0) :
    (A.move V r).a V = A.a V / (1+r*A.b V) := by
  rw [move_a]
  field_simp
  ring

lemma move_valid (h : A.Valid) (hr : 1+r*A.b V ≠ 0) : (A.move V r).Valid := by
  refine ⟨h.nz,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [move,h.left,h.right]
  · simp [move,h.right]
  · change A.π (A.J+r • V.v) - _ * A.ψ (A.J+r • V.v) = 0
    simp only [map_add,map_smul,h.leftJ,h.rightJ,smul_eq_mul,zero_add]
    change r*A.a V - r*A.a V/(1+r*A.b V)*(1+r*A.b V) = 0
    rw [div_mul_cancel₀ _ hr,sub_self]
  · change (1+r*A.b V)⁻¹ * A.ψ (A.J+r • V.v) = 1
    simp only [map_add,map_smul,h.rightJ,smul_eq_mul]
    exact inv_mul_cancel₀ hr
  · simp [move,h.leftZ,h.rightZ]
  · simp [move,h.rightZ]
  intro y hy hz hp
  have hh : A.ψ y = 0 := (mul_eq_zero.mp
    (show (1+r*A.b V)⁻¹ * A.ψ y = 0 from hz)).resolve_left (inv_ne_zero hr)
  exact h.separate y (by simpa [move,hh] using hy) hh hp

lemma move_ell (hr : 1+r*A.b V ≠ 0) (x : State) :
    (A.move V r).ell V x = A.ell V x/(1+r*A.b V) := by
  rw [ell_apply,move_actual hr,move_b,ell_apply]
  change A.p (V.D x) - _*A.p (A.E.D x) +
    _*(A.dp x-r*A.p (V.D x)) = _
  field_simp
  ring

lemma move_G (hr : 1+r*A.b V ≠ 0) :
    (A.move V r).G V = A.G V / (1+r*A.b V) := move_ell hr A.U

lemma move_S (hr : 1+r*A.b V ≠ 0) : (A.move V r).S V = A.S V := by
  rw [S,move_G hr,move_actual hr,div_div_div_cancel_right₀ hr,S]

lemma move_change (A : Point) (V W : Jet) (r : ℝ) :
    (A.move V r).change W = A.change W + r*A.pair V W := by
  simp [change,move,pair,bracket]
  ring

lemma move_price (A : Point) (V : Jet) (r : ℝ) :
    (A.move V r).change V = A.change V := by rw [move_change,pair_self,mul_zero,add_zero]

end Point
end Transport
end STLC3
