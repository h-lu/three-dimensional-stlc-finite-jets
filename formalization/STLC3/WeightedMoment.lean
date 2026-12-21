/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TurnBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

variable {d : Label m × Bool} {P₀ : Pattern C} {a b c : Value tiny}

variable {τ : Bool}
namespace Charged
variable (h : S.Charged P₀ i true T) (hv : S.Charged P₀ j false M)


include h in
lemma weighted_p (hq : a*S.Q C ≪ₐ R) (hg : a*P₀.G S ≪ₐ R)
    (ht : a*(T*C.d₀ i S) ≪ₐ R) : a*S.P C ≪ₐ R := by
  have hx := (h.p_size (left_abs _ _) ((left_abs _ _).trans (right_abs _ _))
    ((right_abs _ _).trans (right_abs _ _))).mul_left a
  rw [mul_add,abs_of_nonneg (add_nonneg (abs_nonneg (P₀.G S)) (abs_nonneg (T*C.d₀ i S))),mul_add] at hx
  exact hx.faint (hq.mul_abs.add (hg.mul_abs.add ht.mul_abs))

include h in
lemma l_mass (hj : (j,false) ∈ P₀.roles) (hq : S.Q C ≲ₐ R)
    (hg : P₀.G S ≲ₐ R) (ht : T*C.l₀ j S ≲ₐ R) : C.l₀ j S*S.mass ≪ₐ R := by
  have hu : C.l₀ j S ≪ₐ 1 := h.unit h.valid hj
  have hy := (hu.bounded _).trans hq
  have hz := h.weighted_p hy ((hu.bounded _).trans hg) (i := i)
  have hd : C.l₀ j S*(T*C.d₀ i S) ≪ₐ R := by
    rw [mul_left_comm,← mul_assoc]
    exact ht.mul_small h.small_unit
  rw [S.mass_eq C,mul_add]
  exact (hz hd).mul_abs.add hy.mul_abs

include h in
lemma l_charge (hj : (j,false) ∈ P₀.roles) (hq : S.Q C ≲ₐ R)
    (hg : P₀.G S ≲ₐ R) (ht : T*C.l₀ j S ≲ₐ R) :
    C.l₀ j S*S.z ≪ₐ R :=
  h.toBasic.z_error (h.l_mass hj hq hg ht) ((h.budget.mul_right _).trans ht).swap

include h in
lemma side_weight (hj : (j,false) ∈ P₀.roles) (hq : S.Q C ≲ₐ R)
    (hg : P₀.G S ≲ₐ R) (ht : T*C.l₀ j S ≲ₐ R)
    (he : X.vertex j 0 ≠ 0 → T*C.l₀ j S ≪ₐ R) :
    C.l₀ j S*S.vx (C.vector j)*S.px ≪ₐ R := by
  rw [mul_assoc]
  by_cases hs : X.vertex j 0 = 0
  · exact ((((h.toBasic.vx_slow C hs).mul_right _).trans S.xp_size).mul_left _).faint
      (h.l_mass hj hq hg ht)
  have hx := (h.valid.l_radial hj h.toReport hs).ratio_small h.xp.ne'
  have hd : C.l₀ j S/S.x*(T*C.d₀ i S) ≪ₐ R := by
    rw [mul_left_comm]
    apply ((h.valid.d_size h.member S).1.mul_left _ |>.mul_left _).faint
    rw [div_mul_cancel₀ _ h.xp.ne']
    exact he hs
  have hp := h.weighted_p ((hx.bounded _).trans hq) ((hx.bounded _).trans hg) hd
  have hp' := (((S.p_size C).2.mul_left _).faint hp)
  rw [Xp,← mul_assoc,div_mul_cancel₀ _ h.xp.ne'] at hp'
  rw [mul_left_comm]
  exact Faint.unit_mul (h.toBasic.vx_bound C _) hp'

end Charged
end Spot
end FastSector

end STLC3
