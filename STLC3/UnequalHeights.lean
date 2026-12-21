/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TransversePortion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
variable {R : Type} [_root_.Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y z u v w a b c : R}


lemma Faint.later (h : x ≪ₐ 1) {i j : ℕ} (he : i < j) : x^j ≪ₐ x^i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le he.le
  have hh := h.pow (show 0 < k by omega)
  rw [one_pow] at hh
  rw [pow_add,mul_comm]
  exact hh.bounded _

lemma power_unique (h : x ≪ₐ 1) (hx : x ≠ 0) {i j : ℕ} (he : x^i ≍ₐ x^j) :
    i = j := by
  rcases lt_trichotomy i j with hh|hh|hh
  · exact ((h.later hh).not_ge (pow_ne_zero _ hx) he.1).elim
  · exact hh
  exact ((h.later hh).not_ge (pow_ne_zero _ hx) he.2).elim

lemma Equiscale.remove (h : x*y ≍ₐ u*v) (hx : x ≍ₐ u) (hu : u ≠ 0) :
    y ≍ₐ v := by
  have he := (hx.symm.mul (comparable_self y)).trans h
  rw [mul_comm u,mul_comm u] at he
  exact he.cancel hu

lemma Equiscale.denominator (h : x/y ≍ₐ x/z) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    y ≍ₐ z := by
  have hu := h.symm.mul (comparable_self (y*z))
  rw [mul_comm y z,mul_comm (x/z),mul_assoc,mul_comm z,mul_assoc,div_mul_cancel₀ _ hz,mul_left_comm (x/y),
    div_mul_cancel₀ _ hy] at hu
  exact hu.cancel hx

lemma Equivalent.not_double (h : x ∼ₐ y) (hx : 0 < x) : ¬ 2*x ≤ y := by
  intro hh
  have he := h.symm.error.lt hx
  linarith [le_abs_self (y-x)]

end Scale

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

variable {d : Label m × Bool} {P₀ : Pattern C} {a b c : Value tiny}

namespace Charged
variable (h : S.Charged P₀ i false T)
include h


lemma equal_order (hj : (j,false) ∈ P₀.roles) (hp : T ≍ₐ M)
    (he : T*C.l₀ i S ≍ₐ M*C.l₀ j S) : V.height i = V.height j := by
  have hh := he.remove hp (hp.symm.ne h.pos.ne')
  have hu := (h.valid.l_size h.member S).symm.trans (hh.trans (h.valid.l_size hj S))
  exact power_unique h.toBasic.small h.xp.ne' (hu.denominator h.yp.ne'
    (pow_ne_zero _ h.xp.ne') (pow_ne_zero _ h.xp.ne'))

end Charged
end Spot
end FastSector

end STLC3
