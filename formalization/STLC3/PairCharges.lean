/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PairFormula
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hinge
open PrefixForm
variable {ι V α : Type*} [Fintype ι] [LinearOrder ι] [LinearOrder α]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : Data ι V} {P : Pairs α ι} {l dl : ι → ℝ} {live : ι → Prop}

/-- For inactive slots only the vanishing of the duration velocity
is needed. No stationarity equality is imposed on them. -/
structure Charged (A : Data ι V) (live : ι → Prop) (l : ι → ℝ)
    (r : V →L[ℝ] ℝ) : Prop where
  start : r A.start = 0
  inactive : ∀ i, ¬live i → A.speed i = 0
  active : ∀ i, live i → r (A.e i) = -l i

variable {r : V →L[ℝ] ℝ}

lemma Charged.part (h : Charged A live l r) (i : ι) :
    r (A.part i) = -before (fun j => l j * A.speed j) i := by
  rw [Data.part,map_add,h.start,zero_add,before,before,map_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · by_cases hj : live j
    · rw [map_smul,h.active _ hj,smul_eq_mul]
      ring
    simp [h.inactive _ hj]
  simp

lemma Charged.bill (h : Charged A live l r) (a : α)
    (ha : live (P.i a) ∧ live (P.j a)) :
    r (P.vector A a) = -P.prior A l a := by
  simp only [Pairs.vector,Data.variation,map_add,map_smul,smul_eq_mul,
    h.part,h.active _ ha.1,h.active _ ha.2,Pairs.prior,Pairs.cost]
  ring

def Data.differentiated (A : Data ι V) (W : Axis) : V →L[ℝ] ℝ :=
  A.H.flip A.whole + W.comp A.D

lemma whole_eq {W : Axis} (h : Charged A live dl (A.differentiated W)) (a : α)
    (ha : live (P.i a) ∧ live (P.j a)) :
    A.H (P.vector A a) A.whole = -P.prior A dl a - W (A.D (P.vector A a)) := by
  have he := h.bill a ha
  rw [eq_sub_iff_add_eq]
  exact he

theorem Pairs.from_charges {w W : Axis} {k : ι → State}
    (h : Charged A live l (w.comp A.D)) (hd : Charged A live dl (A.differentiated W))
    (ha : ∀ a, live (P.i a) ∧ live (P.j a))
    (hn : ∀ i, w (k i) = 1) (hv : ∀ a, ∃ t : ℝ, A.D (P.vector A a) = t • k (P.i a)) :
    Formula (P.mixed A) P.i (P.diag A) P.σ (P.cost l) (P.cost dl)
      (before fun i => l i * A.speed i) (before fun i => dl i * A.speed i)
      (fun i => -W - after A.changeRow i) k (P.row A) := by
  refine P.formula A l dl k W ?_ (fun a => whole_eq hd _ (ha a))
  intro a
  obtain ⟨t,ht⟩ := hv a
  have he := h.bill a (ha a)
  rw [ContinuousLinearMap.comp_apply,ht,map_smul,hn,smul_eq_mul,mul_one] at he
  rwa [← he]

end Hinge
end STLC3
