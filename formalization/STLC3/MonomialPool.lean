/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TraceControl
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
    {w : PlaneWeight} {k l n : ℕ} {f g : ℝ × ℝ → ℝ} {Ξ : Finset Power}

namespace Monom

variable {ι : Type} {Ω : Set ι} {δ : ι → ℕ × ℕ} {A : ι → ℝ × ℝ → ℝ} {j : ι}


def pool (Ω : Set ι) (δ : ι → ℕ × ℕ) (A : ι → ℝ × ℝ → ℝ) :=
  {e | ∃ j ∈ Ω, ∃ a ∈ support (A j), δ j + a = e}

def coeff (f : ℝ × ℝ → ℝ) (a e : ℕ × ℕ) :=
  if a ≤ e then Taylor.cell f (e.1-a.1) (e.2-a.2) else 0

lemma coeff_add (f : ℝ × ℝ → ℝ) (a b : ℕ × ℕ) :
    coeff f a (a+b) = Taylor.cell f b.1 b.2 := by
  rw [coeff,ite_eq_left (show a ≤ a+b from ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩)]
  simp

lemma coeff_ne (he : coeff f a e ≠ 0) :
    ∃ b ∈ support f, a+b=e := by
  by_cases ha : a ≤ e
  · rw [coeff,ite_eq_left ha] at he
    exact ⟨e-a,he,Prod.ext (Nat.add_sub_of_le ha.1) (Nat.add_sub_of_le ha.2)⟩
  exact (he (ite_eq_right ha)).elim

lemma coeff_iff :
    coeff f a e ≠ 0 ↔ ∃ b ∈ support f, a+b=e := by
  refine ⟨coeff_ne,?_⟩
  rintro ⟨b,hb,rfl⟩
  rw [coeff_add]
  exact hb

lemma pool_iff : e ∈ pool Ω δ A ↔ ∃ j ∈ Ω, coeff (A j) (δ j) e ≠ 0 :=
  exists_congr fun _ => and_congr_right fun _ => coeff_iff.symm

lemma First.pool_bound (h : First (pool Ω δ A) e x y) (hj : j ∈ Ω)
    (hb : b ∈ support (A j)) :
    val (δ j) x y * val b x y ≲ₐ val e x y := by
  rw [← val_add]
  by_cases he : δ j + b = e
  · rw [he]
  exact (h.2 _ ⟨j,hj,b,hb,rfl⟩ he).weak

lemma First.member (h : First (pool Ω δ A) e x y) (hj : j ∈ Ω)
    (hx : 0 < x) (hy : 0 < y) (hb : b ∈ support (A j))
    (he : δ j + b = e) : First (support (A j)) b x y := by
  subst e
  refine ⟨hb,fun a ha hne => ?_⟩
  have ht := h.2 _ ⟨j,hj,a,ha,rfl⟩ (fun he => hne (add_left_cancel he))
  rw [val_add,val_add] at ht
  exact ht.remove_left (val_pos _ hx hy).ne'

end Monom
end FastSector

end STLC3
