/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ReplaceContradiction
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


def amountAt (f : Family B D F i X univ K) (C : Lens V) (x : Fin n) :=
  f.slotCharge x*C.l₀ (i x) (f.spot C x 1)

structure Rise (h : f.Node a I) (P : FastSector.Pattern C) (g : Fin B)
    (l r : ℕ) (x j j' z : Fin n) : Prop extends h.Passage P g l r x j j' z where
  nonzero : P.key ≠ 0
  positive : 0 < P.a
  degree : 0 < P.b
  drop : (f.spot C z 0).x ≪ₐ (f.spot C x 1).x
  fee_eq : amountAt f C x ≍ₐ P.G (f.spot C z 0)
  minor : f.slotCharge x*(f.spot C x 1).x ≪ₐ amountAt f C x
  strong : 1 < P.b → ∃ J : Individual C (i x), h.Reads g J ∧
    0 < J.a ∧ 0 < J.amount (f.spot C x 1) ∧ J.amount (f.spot C x 1) ≍ₐ amountAt f C x

namespace Rise
variable (W : h.Rise P g l r x j j' z) (A : f.Scene b α μ R k)
    {J : Individual C (i x)} {z₀ : Fin n}
include W A


lemma fee_order :
    HasOrder (amountAt f C x) (priceOrder (h.groupCharge g)+
      ((f.spot C x 1).ordY - V.height (i x)*(f.spot C x 1).ordX)) := by
  have hh := W.initial A
  rw [← priceOrder_eq (W.charge W.left.cell)]
  exact (A.slot_order _).mul (hh.l_order hh.valid hh.member)

lemma price :
    priceOrder (h.groupCharge g) = V.height (i x)*(f.spot C x 1).ordX +
      (P.a:ℝ)*(f.spot C z 0).ordX + ((P.b:ℝ)-1)*(f.spot C x 1).ordY := by
  have hd := W.final A
  have he := (W.fee_order A).eq (hd.profile_order W.nonzero) W.fee_eq
  rw [← (W.initial A).y_order.eq hd.y_order (W.passage_level A).size] at he
  linarith

lemma base (hb : 1 < P.b) :
    (f.spot C x 1).z ≲ₐ amountAt f C x ∧ f.paid x ≲ₐ amountAt f C x := by
  obtain ⟨J,U,_,_,hg⟩ := W.strong hb
  have hs : J.Size (f.spot C x 1) (f.slotCharge x) (amountAt f C x) :=
    ⟨W.minor.weak,hg.1,same _⟩
  exact ⟨(W.hold A U hs W.minor).level,(f.paid_size _).trans (W.estimate A U hs).1⟩

end Rise
end Node
end Hierarchy.Family

end STLC3
