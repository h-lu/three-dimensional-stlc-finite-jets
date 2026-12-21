/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PivotConversion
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

variable {e : FastLabel F X}

open Monom
namespace Spot
variable {f : Space → ℝ} {u₀ : ℝ × ℝ → ℝ}

variable {Ξ : Finset Power} {a₀ b₀ : ℕ × ℕ}

def Distinct (S : Spot) (Ξ : Finset Power) :=
  ∀ a b, tests {a,b} ⊆ Ξ → val a S.x S.y ≍ₐ val b S.x S.y → a = b

namespace Distinct
variable (he : S.Distinct Ξ)
include he

lemma shift (hx : D.x ≍ₐ S.x) (hy : D.y ≍ₐ S.y) : D.Distinct Ξ := by
  intro a b ht hh
  exact he a b ht ((((hx.pow _).mul (hy.pow _)).symm.trans hh).trans
    ((hx.pow _).mul (hy.pow _)))

lemma only_y (h : S.Basic) (ht : tests {P.key,(V.cap,k)} ⊆ Ξ)
    (hh : P.G S ≍ₐ S.y^k) : P.a = 0 := by
  by_cases hk : P.key = 0
  · simp [Pattern.a,hk]
  have ha := hh.mul (comparable_self (S.x^V.cap))
  rw [P.value h hk,mul_comm (S.y^k)] at ha
  have hb := he _ _ ht ha
  rw [Pattern.a,ite_eq_right hk,hb]
  simp

lemma parallel {V' : View H} {C' : Lens V'} {Q : Pattern C'}
    (h : S.Basic) (hx : D.x ≍ₐ S.x) (hy : D.y ≍ₐ S.y)
    (ht : tests {P.key+(V'.cap,0),Q.key+(V.cap,0)} ⊆ Ξ)
    (hp : P.key ≠ 0) (hq : Q.key ≠ 0) (hh : P.G S ≍ₐ Q.G D) :
    P.a = Q.a ∧ P.b = Q.b := by
  have hu : Q.G D ≍ₐ Q.G S := by
    rw [Pattern.G,Pattern.G,ite_eq_right hq,ite_eq_right hq]
    have hv : val Q.key D.x D.y ≍ₐ val Q.key S.x S.y := (hx.pow _).mul (hy.pow _)
    have hn := pow_ne_zero V'.cap h.xp.ne'
    have hm := (hx.pow _).ne hn
    exact ⟨(hv.1.right _).trans ((hx.2.pow _).divisor_swap hn hm _),
      (hv.2.right _).trans ((hx.1.pow _).divisor_swap hm hn _)⟩
  have hl := (hh.trans hu).mul (comparable_self (S.x^V.cap*S.x^V'.cap))
  have hh' := he _ _ ht (by
    rw [val_add,val_add,← P.value h hp,← Q.value h hq]
    simp only [val,pow_zero,mul_one,mul_assoc]
    rwa [mul_comm (S.x^V'.cap)])
  have ha := congrArg Prod.fst hh'
  have hb := congrArg Prod.snd hh'
  simp only [Prod.fst_add,Prod.snd_add,add_zero] at ha hb
  rw [Pattern.a,Pattern.a,ite_eq_right hp,ite_eq_right hq,Pattern.b,Pattern.b]
  exact ⟨by omega,hb⟩

end Distinct
end Spot
end FastSector

end STLC3
