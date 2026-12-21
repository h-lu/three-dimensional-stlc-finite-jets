/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MonomialFront
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame.Preparation Taylor
variable {e a b c : ℕ × ℕ} {s t : Set (ℕ × ℕ)} {x y u v : Value tiny}
    {w : PlaneWeight} {k l n : ℕ} {f g : Plane → ℝ} {Ξ : Finset Power}

namespace Monom


lemma tie_formula (ha : a.1 < b.1) (hb : b.2 < a.2) (x y : Value tiny) :
    val a x y = y^(tie a b).d * (x^a.1*y^b.2) ∧
    val b x y = x^(tie a b).n * (x^a.1*y^b.2) := by
  simp only [val,tie,max_eq_right (show 1 ≤ a.2 - b.2 by omega)]
  constructor
  · rw [mul_left_comm,← pow_add,Nat.sub_add_cancel hb.le]
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel ha.le]

lemma First.congr (h : First s a x y) (hx : x ≍ₐ u) (hy : y ≍ₐ v) :
    First s a u v := by
  refine ⟨h.1,fun b hb hne => ?_⟩
  exact ((hx.2.pow _).mul (hy.2.pow _)).faint
    ((h.2 b hb hne).trans ((hx.1.pow _).mul (hy.1.pow _)))

lemma first_of_front (ha : a ∈ front s) (hx : x ≪ₐ 1) (hy : y ≪ₐ 1)
    (hh : ∀ b ∈ front s, b ≠ a → val b x y ≪ₐ val a x y) :
    First s a x y := by
  refine ⟨ha.1,fun b hb hne => ?_⟩
  obtain ⟨c,hc,hl⟩ := minimal hb
  by_cases he : c = a
  · subst c; exact val_lt hx hy hl hne.symm
  have ht := hh _ hc he
  by_cases hp : c = b
  · exact hp ▸ ht
  exact (val_lt hx hy hl hp).trans ht.weak

end Monom
end FastSector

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
variable {P Q : ℝ → State} {e e' : ℕ × ℕ} {E : Set (ℕ × ℕ)}
namespace Stable
variable (S : h.Stable V Ξ l r) (U : h.BetweenPowers V Ξ l r)
include S U


lemma split {ν : Power} (hc : ν ∈ Ξ) :
    (∀ Q, h.Inside l r Q → (V.rad Q)^ν.n ≪ₐ (V.width Q)^ν.d) ∨
    (∀ Q, h.Inside l r Q → (V.width Q)^ν.d ≪ₐ (V.rad Q)^ν.n) := by
  have hp := S.toWindow.before.inside
  by_cases he : (V.width (pointTime f (h.markTime l)))^ν.d ≲ₐ
      (V.rad (pointTime f (h.markTime l)))^ν.n
  · right
    intro Q hq
    exact smaller fun hn => U _ hc (S.resonant hc hp
      ⟨he,(S.powers_agree hc hp hq).2.mpr hn⟩)
  exact .inl fun _ hq => smaller fun hn => he ((S.powers_agree hc hp hq).1.mpr hn)

lemma compare {e e' : ℕ × ℕ} (ho : e.1 < e'.1) (ht : e'.2 < e.2)
    (hc : tie e e' ∈ Ξ) :
    (∀ Q, h.Inside l r Q → val e (V.rad Q) (V.width Q) ≪ₐ val e' (V.rad Q) (V.width Q)) ∨
    (∀ Q, h.Inside l r Q → val e' (V.rad Q) (V.width Q) ≪ₐ val e (V.rad Q) (V.width Q)) := by
  rcases S.split U hc with ha|ha
  · right; intro Q hq
    rw [(tie_formula ho ht _ _).1,(tie_formula ho ht _ _).2]
    exact (ha _ hq).mul_right _
  left; intro Q hq
  rw [(tie_formula ho ht _ _).1,(tie_formula ho ht _ _).2]
  exact (ha _ hq).mul_right _

end Stable
end Node
end Hierarchy.Family

end STLC3
