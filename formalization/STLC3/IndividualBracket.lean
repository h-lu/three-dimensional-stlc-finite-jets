/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.IndividualCharge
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

open Monom
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}

variable {N a b : Value tiny} {E : Spot}

variable {J : Individual C j}

def thrust (S : Spot) (J : Individual C j) (M : Value tiny) :=
  -(scalar tiny (J.a:ℝ)*J.amount S) + scalar tiny (V.height j)*(M*C.l₀ j S)

lemma thrust_bound (hf : J.amount S ≲ₐ R) (hl : M*C.l₀ j S ≲ₐ R) : S.thrust J M ≲ₐ R :=
  (Dominated.neg_left.mpr ((scalar_size _ _).unit_mul hf)).add ((scalar_size _ _).unit_mul hl)

namespace Charged
variable (h : S.Charged P j false M) (hj : J.Leads S)
include h hj

lemma jacobian (hm : S.mass ≲ₐ R) (hy : R ≲ₐ S.y)
    (hf : J.amount S ≲ₐ R) (hl : M*C.l₀ j S ≲ₐ R) :
    C.l₀ j S*S.x*S.pay (push (C.vector j) eX) - -S.thrust J M ≪ₐ R := by
  have hu := h.toBasic.majorant (grad_an (C.u_an j) eX)
  have ha : C.l₀ j S*(S.x*S.eval (grad (C.u j) eX))*S.px ≪ₐ R := by
    rw [mul_assoc _ _ S.px,mul_right_comm S.x]
    exact (h.small_unit.bounded _).trans (((same _).mul_bound hu).trans (S.xp_size.trans hm))
  have hb := h.l_axis h.valid h.member hm hy (h.z_err hm hl)
  have hc := h.derivative hj hm hf hl
  have hd := Faint.unit_mul (scalar_size tiny (V.height j)) (h.value hj hm hf hl)
  have he : scalar tiny (J.key.1:ℝ) = scalar tiny (J.a:ℝ) + scalar tiny (V.height j) := by
    change _ = scalar tiny ((J.a:ℝ)+V.height j)
    congr 1
    simp [Individual.a]
  rw [he] at hc
  rw [h.toBasic.push_pay,thrust]
  convert (((ha.add hb).add hc).sub hd) using 1
  ring

lemma bracket (hi : i = V.ref.val) (hm : S.mass ≲ₐ R) (hy : R ≲ₐ S.y)
    (hf : J.amount S ≲ₐ R) (hl : M*C.l₀ j S ≲ₐ R) :
    C.l₀ j S*C.d₀ i S*S.bracket (C.vector j) (C.vector i) - C.sign*S.thrust J M ≪ₐ R := by
  rw [hi,C.reference_d,h.toBasic.reference_bracket]
  have he := (h.jacobian hj hm hy hf hl).scaled_sub (scalar_size tiny (-C.ε))
  change -C.sign*_ - -C.sign*_ ≪ₐ R at he
  convert he using 1
  ring

end Charged
end Spot
end FastSector

end STLC3
