/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RiseOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

namespace Node
variable {h : f.Node a I} {V : View H} {C : Lens V} {ν : Power}
variable {w : PlaneWeight} {ρ : ℝ} {t A₀ L : ℕ} {p : Fin B} {d : Label m}
open Taylor Transport.FlowWord
open MonotoneChart PlaneWeight
variable {j' y : Fin n}
variable {Ξ : Finset Power} 

open FastSector.Monom
variable {P : FastSector.Pattern C} {Ω : Set (Label m × Bool)} {Q : ℝ → State}

variable {c e o w₀ : ℕ} {τ : Bool}


variable {x z j₀ j₁ : Fin n} {M T N₀ : Value tiny} {σ : ℝ}

namespace Rise
variable (W : h.Rise P g l r x j j' z) (A : f.Scene b α μ R k)
    {J : Individual C (i x)} {z₀ : Fin n}
include W A

variable (W₀ : h.Rise P g l r y j₀ j₁ z₀)
include W₀


omit A in
lemma decreases (he : z₀ < x) :
    (f.spot C x 1).x ≪ₐ (f.spot C y 1).x ∧ (f.spot C z 0).x ≪ₐ (f.spot C z₀ 0).x := by
  have hh := ((W.follows W₀.right.cell W.left.cell he (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)).dx W.neg).weak
  exact ⟨hh.faint W₀.drop,W.drop.trans hh⟩

lemma repeated (he : z₀ < x) (hi : V.height (i y) = V.height (i x)) :
    1 < P.b ∧ (f.spot C y 1).y ≪ₐ (f.spot C x 1).y ∧ amountAt f C y ≪ₐ amountAt f C x := by
  obtain ⟨hx,hz⟩ := W.decreases W₀ he
  have hy := (W.initial A).x_order.gt (W₀.initial A).x_order hx
  have hu := (W.final A).x_order.gt (W₀.final A).x_order hz
  have hv := mul_lt_mul_of_pos_left hu (show (0:ℝ) < P.a by exact_mod_cast W.positive)
  have hn := mul_le_mul_of_nonneg_left hy.le (Nat.cast_nonneg (α := ℝ) (V.height (i x)))
  have ht := W₀.price A
  rw [hi,W.price A] at ht
  have hb : 1 < P.b := by
    by_contra ho
    have h₁ : P.b = 1 := le_antisymm (le_of_not_gt ho) W.degree
    rw [h₁,Nat.cast_one,sub_self,zero_mul,zero_mul] at ht
    linarith
  have hs : (f.spot C x 1).ordY < (f.spot C y 1).ordY := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left h
      (sub_nonneg.mpr (show (1:ℝ) ≤ P.b by exact_mod_cast hb.le))
    linarith
  refine ⟨hb,(W₀.initial A).y_order.faint (W.initial A).y_order hs,?_⟩
  apply (W₀.fee_order A).faint (W.fee_order A)
  rw [hi]
  linarith

theorem impossible (hk : H.Economical K) (he : z₀ < x)
    (hi : V.height (i y) = V.height (i x)) (G : Spare i V y x) : False := by
  obtain ⟨hb,hy,hm⟩ := W.repeated A W₀ he hi
  obtain ⟨hz,hg⟩ := W₀.base A hb
  obtain ⟨J,U,ha,hp,hs⟩ := W.strong hb
  have ht := ((W.charge W.left.cell).1.trans (W.charge W₀.left.cell).2).mul_right
    (f.spot C y 1).x
  exact W.improvement A U hk G (W₀.initial A).toBasic ⟨W.minor.weak,hs.1,same _⟩ hs.2 hp ha
    (W.decreases W₀ he).1 W.drop hy (hz.faint hm) (ht.faint (W₀.minor.trans hm.weak))
    (hg.faint hm)

end Rise
end Node
end Hierarchy.Family

end STLC3
