/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VerticalGradient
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


def drive (S : Spot) (P₀ : Pattern C) (i : Label m) (T : Value tiny) :=
  -(scalar tiny ((P₀.a : ℝ)*P₀.B i)*P₀.G S) + scalar tiny (V.height i)*(T*C.l₀ i S)

lemma drive_bound (hg : P₀.G S ≲ₐ R) (ht : T*C.l₀ i S ≲ₐ R) :
    S.drive P₀ i T ≲ₐ R :=
  (Dominated.neg_left.mpr ((scalar_size _ _).unit_mul hg)).add ((scalar_size _ _).unit_mul ht)

lemma drive_small (hg : P₀.G S ≪ₐ R) (ht : T*C.l₀ i S ≪ₐ R) :
    S.drive P₀ i T ≪ₐ R :=
  (Faint.neg_left.mpr (Faint.unit_mul (scalar_size _ _) hg)).add (Faint.unit_mul (scalar_size _ _) ht)

end Spot
end FastSector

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


lemma transverse_rate (hm : S.mass ≲ₐ R) (hg : P₀.G S ≲ₐ R) (ht : T*C.l₀ i S ≲ₐ R)
    (hz : S.z ≪ₐ S.x^V.height i) :
    C.l₀ i S*S.Xrate (C.vector i) - S.drive P₀ i T ≪ₐ R := by
  have hv := h.v_minor h.valid h.member ((S.p_small C).trans hm)
  have hu := h.toBasic.majorant (grad_an (C.u_an i) eX)
  have ha : C.l₀ i S*(S.x*S.eval (grad (C.u i) eX))*S.px ≪ₐ R := by
    rw [mul_assoc _ _ S.px,mul_right_comm S.x]
    exact (h.small_unit.bounded _).trans (((same _).mul_bound hu).trans (S.xp_size.trans hm))
  have hf := h.l_side hm ht hz
  have he := (P₀.vertical h.toBasic h.lead h.member (h.entry _)).2.1
  have hh := h.grad_x he (h.z_err hm ht) hg
  change C.l₀ i S*(S.x*S.eval (grad (C.g i) eX))*S.pz -
    scalar tiny (((P₀.a:ℝ)+V.height i)*P₀.B i)*P₀.G S ≪ₐ R at hh
  have hy := Faint.unit_mul (scalar_size tiny (V.height i)) (h.transverse hm hg ht)
  have heq : scalar tiny (((P₀.a:ℝ)+V.height i)*P₀.B i) =
      scalar tiny ((P₀.a:ℝ)*P₀.B i) + scalar tiny (V.height i)*scalar tiny (P₀.B i) := by
    rw [add_mul]; rfl
  rw [heq] at hh
  rw [Xrate,h.toBasic.push_pay,drive]
  convert ((hv.sub ha).sub hf |>.sub hh).add hy using 1
  ring

end Charged
end Spot
end FastSector

end STLC3
