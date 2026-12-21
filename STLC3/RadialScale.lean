/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProfileOrder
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


def Pattern.Quiet (P : Pattern C) := ∀ d, (d,true) ∈ P.roles → P.A d = 0

end FastSector

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

variable {d : Label m × Bool} {P₀ : Pattern C} {a b c : Value tiny}

variable {E : Spot}


structure RadialScale (S : Spot) (P₀ : Pattern C) (T R : Value tiny) : Prop where
  profile : P₀.G S ≲ₐ R
  minor : P₀.G S ≪ₐ R ∨ P₀.Quiet
  cost : S.y*(T*S.x) ≪ₐ R

namespace RadialScale
variable (h : S.RadialScale P₀ T R)
include h

lemma extend (he : R ≲ₐ M) : S.RadialScale P₀ T M :=
  ⟨h.profile.trans he,h.minor.imp_left fun h => h.trans he,h.cost.trans he⟩

lemma price (ht : M ≲ₐ T) : S.RadialScale P₀ M R :=
  ⟨h.profile,h.minor,((ht.mul_right _).mul_left _).faint h.cost⟩

lemma shift (hg : P₀.G D ≲ₐ P₀.G S) (ht : D.y*(T*D.x) ≪ₐ R) :
    D.RadialScale P₀ T R :=
  ⟨hg.trans h.profile,h.minor.imp_left fun h => hg.faint h,ht⟩

lemma moves (hx : D.x ≲ₐ S.x) (hy : D.y ≲ₐ S.y) :
    D.y*(T*D.x) ≪ₐ R := (hy.mul (hx.mul_left T)).faint h.cost

lemma between (hd : D.RadialScale P₀ T R) (hs : S.Basic) (hu : D.Basic) (hv : E.Basic)
    (hy : E.y ≲ₐ S.y) (hy' : E.y ≲ₐ D.y) (hx : S.x ≲ₐ E.x ∧ E.x ≲ₐ D.x ∨
      E.x ≲ₐ S.x ∧ D.x ≲ₐ E.x) : E.RadialScale P₀ T R := by
  rcases hx with ⟨hle,hge⟩|⟨hle,hge⟩ <;> rcases le_total 0 P₀.a with ha|ha
  · exact hd.shift (P₀.rising hv hu ha hge hy') (hd.moves hge hy')
  · exact h.shift (P₀.falling hv hs ha hle hy) (hd.moves hge hy')
  · exact h.shift (P₀.rising hv hs ha hle hy) (h.moves hle hy)
  exact hd.shift (P₀.falling hv hu ha hge hy') (h.moves hle hy)

end RadialScale

structure HPath (S D : Spot) (P₀ : Pattern C) (T : Value tiny) : Prop where
  first : S.Report P₀
  last : D.Report P₀
  rising : 0 < C.ε → Under S.x D.x
  falling : C.ε < 0 → Under D.x S.x
  level : S.y ∼ₐ D.y
  travel : ∀ R, S.RadialScale P₀ T R → D.RadialScale P₀ T R → S.Q C ≲ₐ R → S.Q C - D.Q C ≪ₐ R

end Spot
end FastSector

end STLC3
