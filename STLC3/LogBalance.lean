/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WeightEquations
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


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}


namespace Pattern

def coefX (P : Pattern C) := scalar tiny (P.a:ℝ)
def coefY (P : Pattern C) := scalar tiny (P.b:ℝ)
def logCoeff (P : Pattern C) (i : Label m) := (P.a:ℝ)+P.b*V.height i

lemma cx (P : Pattern C) : P.coefX ≲ₐ 1 := scalar_size _ _
lemma cy (P : Pattern C) : P.coefY ≲ₐ 1 := scalar_size _ _
lemma cx_neg (h : P.a < 0) : P.coefX < 0 :=
  along_lt.mpr (eventually_const.mpr (show (P.a:ℝ) < 0 by exact_mod_cast h))
lemma cy_pos (h : 0 < P.b) : 0 < P.coefY := scalar_pos.mpr (Nat.cast_pos.mpr h)
lemma cy_lower (h : 0 < P.b) : 1 ≲ₐ P.coefY := scalar_unit _ (Nat.cast_pos.mpr h)

end Pattern

namespace Spot
def balance (S : Spot) (P : Pattern C) := P.coefY*S.P C + P.coefX*S.Q C

lemma torque_eq (P : Pattern C) (S : Spot) (i : Label m) :
    S.torque P i = P.coefX*(scalar tiny (P.B i)*P.G S) := by
  rw [torque,← mul_assoc]; rfl

lemma scaled_q (hq : S.Q C - (scalar tiny (P.B i)*P.G S + T*C.l₀ i S) ≪ₐ R) :
    P.coefX*S.Q C - (S.torque P i + P.coefX*(T*C.l₀ i S)) ≪ₐ R := by
  rw [torque_eq,← mul_add]
  exact hq.scaled_sub P.cx

lemma balance_eq (hq : S.Q C - (scalar tiny (P.B i)*P.G S + T*C.l₀ i S) ≪ₐ R) :
    S.balance P - (P.coefY*P.offset i T S+scalar tiny (P.logCoeff i)*(T*C.l₀ i S)) ≪ₐ R := by
  have he : scalar tiny (P.logCoeff i) = P.coefX+P.coefY*scalar tiny (V.height i) := rfl
  have hu : P.coefY*scalar tiny (P.share i)*P.G S = -S.torque P i := by
    rw [mul_comm P.coefY,Pattern.coefY,P.share_mul,neg_mul]; rfl
  rw [balance,Pattern.offset,Pattern.primitive,he]
  convert scaled_q hq using 1
  linear_combination hu

lemma balance_step (hs : S.Q C - (scalar tiny (P.B i)*P.G S + T*C.l₀ i S) ≪ₐ R)
    (hd : D.Q C - (scalar tiny (P.B i)*P.G D + T*C.l₀ i D) ≪ₐ R)
    (hp : P.offset i T S-P.offset i T D ≪ₐ R) :
    S.balance P - D.balance P -
      scalar tiny (P.logCoeff i)*(T*C.l₀ i S - T*C.l₀ i D) ≪ₐ R := by
  convert ((balance_eq hs).sub (balance_eq hd)).add (hp.scaled_sub P.cy) using 1
  ring

lemma Close.balance (h : S.Close D 0) (P : Pattern C) (hd : D.mass ≲ₐ R) :
    S.balance P - D.balance P ≪ₐ R := by
  obtain ⟨hp,hq⟩ := h.signed C (no_size _) hd
  rw [Spot.balance,Spot.balance,add_sub_add_comm]
  exact (hp.scaled_sub P.cy).add (hq.scaled_sub P.cx)

end Spot
end FastSector

end STLC3
