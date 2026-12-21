/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StripPolynomial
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

variable {S D : Spot} {P : Pattern C}

namespace Lens
variable (C : Lens V)
def heightTime (i : Label m) (x y : Value tiny) :=
  y / (x^V.height i * scalar tiny (C.speed (i,false)))

lemma height_eq (i : Label m) (S : Spot) :
    C.heightTime i S.x S.y = C.l₀ i S := by
  rw [heightTime,C.l_eq,C.speed_v,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  ring

lemma height_compare (i : Label m) (hx : T ∼ₐ S.x) :
    C.heightTime i T S.y ∼ₐ C.l₀ i S := by
  rw [← C.height_eq]
  exact (equivalent_self _).div ((hx.pow _).mul_right _)

end Lens

namespace Pattern
variable (P : Pattern C)

def transverseScale (x y : Value tiny) :=
  if P.key = 0 then 0 else x^P.key.1*y^P.b/x^V.cap

lemma transverse_eq (S : Spot) : P.transverseScale S.x S.y = P.G S := rfl

lemma transverse_compare (hx : T ∼ₐ S.x) : P.transverseScale T S.y ∼ₐ P.G S := by
  rw [← P.transverse_eq,transverseScale,transverseScale]
  split
  · exact equivalent_self _
  exact ((hx.pow _).mul_right _).div (hx.pow _)

def share (i : Label m) := -((P.a : ℝ)*P.B i) / (P.b : ℝ)

lemma share_mul (i : Label m) :
    scalar tiny (P.share i)*scalar tiny P.b = -scalar tiny ((P.a : ℝ)*P.B i) := by
  apply congrArg (scalar tiny) (a₁ := P.share i*(P.b:ℝ)) (a₂ := -((P.a : ℝ)*P.B i))
  by_cases hb : P.B i = 0
  · simp [share,hb]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (P.B_order hb).1.ne')

def primitive (i : Label m) (T : Value tiny) (S : Spot) :=
  scalar tiny (P.share i)*P.G S + scalar tiny (V.height i)*(T*C.l₀ i S)

def offset (i : Label m) (T : Value tiny) (S : Spot) := S.P C - P.primitive i T S

lemma primitive_bound (hg : P.G S ≲ₐ R) (ht : T*C.l₀ i S ≲ₐ R) :
    P.primitive i T S ≲ₐ R :=
  ((scalar_size _ _).unit_mul hg).add ((scalar_size _ _).unit_mul ht)

end Pattern
end FastSector

end STLC3
