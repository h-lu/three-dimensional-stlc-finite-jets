/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BalanceEdges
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


structure FullProfile (S : Spot) (P : Pattern C) (N R : Value tiny) : Prop where
  main : P.G S ≍ₐ R
  minor : N*S.x ≪ₐ R

lemma FullProfile.between (h : S.FullProfile P N R)
    (hd : D.FullProfile P N R) (he : P.G E ≲ₐ P.G S) (hu : P.G D ≲ₐ P.G E)
    (hx : E.x ≲ₐ S.x) : E.FullProfile P N R :=
  ⟨⟨he.trans h.main.1,hd.main.2.trans hu⟩,(hx.mul_left _).faint h.minor⟩

def nonpositive (S : Spot) (P : Pattern C) (R : Value tiny) :=
  P.a < 0 → Slack (S.Q C) 0 R

def Descent (S D : Spot) (P : Pattern C) (R : Value tiny) :=
  D.nonpositive P R → S.nonpositive P R ∧ Slack (D.balance P) (S.balance P) R

lemma Descent.trans (h : S.Descent D P R) (k : D.Descent E P R) : S.Descent E P R :=
  fun he => ⟨(h (k he).1).1,(k he).2.trans (h (k he).1).2⟩

lemma Close.descent (h : S.Close D 0) (P : Pattern C) (hd : D.mass ≲ₐ R) :
    S.Descent D P R := by
  intro hu
  exact ⟨fun hn => (Slack.of_error (h.signed C (no_size _) hd).2).trans (hu hn),
    Slack.of_error (h.balance P hd).reverse⟩

lemma fee_scaled (hx : D.x ∼ₐ S.x) (h : D.y = b*S.y) (C : Lens V) (i : Label m) (T : Value tiny) :
    T*C.l₀ i D ∼ₐ b*(T*C.l₀ i S) := by
  rw [Pattern.fee_ratio,Pattern.fee_ratio,h,mul_left_comm b]
  exact (Pattern.fee_compare C i T hx).mul_right _

lemma profile_scaled (hx : D.x ∼ₐ S.x) (h : D.y = b*S.y) (P : Pattern C) :
    P.G D ∼ₐ b^P.b*P.G S := by
  by_cases hn : P.key = 0
  · rw [Pattern.vanish hn,Pattern.vanish hn,mul_zero]
  rw [Pattern.G,Pattern.G,ite_eq_right hn,ite_eq_right hn,val,val,h,mul_pow,
    mul_left_comm _ (b^_),← mul_div_assoc]
  exact (((hx.pow _).mul_right _).mul_left _).div (hx.pow _)

end Spot
end FastSector

end STLC3
