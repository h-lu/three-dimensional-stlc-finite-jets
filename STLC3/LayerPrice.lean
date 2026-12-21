/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Located
public import STLC3.DepthChoice
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy
open Times Positions

variable {B D n m : ℕ} {θ p : Times n} {h : Times D} {K : ℝ}

def Valid (h : Times D) := ∀ k, h k ∈ Ioc 0 1

def Factors (K : ℝ) (p : Times n) :=
  (∀ i, 0 < p i) ∧ ∀ i j, i < j → K * p i < p j

lemma Factors.spread (hp : Factors K p) (i : Fin n → Label m) (t : Times n) :
    (plan i p t).layout.Spread K := by
  rw [layout,Layout.Spread,List.pairwise_ofFn]
  exact fun k r h => hp.2 k r h

/-- Nonnegative exponents avoid poles at the corner h = 0. The common
product can be absorbed by shrinking the base price. -/
def power (B : ℕ) (i : Fin n) (k : Fin D) := n - grid B D k.val i.val

def weight (B : ℕ) (h : Times D) (i : Fin n) := ∏ k, h k ^ power B i k

def prices (B : ℕ) (θ : Times n) (h : Times D) : Times n := fun i => θ i * weight B h i

def floorPrice (n : ℕ) (h : Times D) := ∏ k, h k ^ n

lemma Valid.floor_pos (hh : Valid h) (n : ℕ) : 0 < floorPrice n h :=
  Finset.prod_pos (fun k _ => pow_pos (hh k).1 _)

lemma Valid.weight_pos (hh : Valid h) (B : ℕ) (i : Fin n) : 0 < weight B h i :=
  Finset.prod_pos (fun k _ => pow_pos (hh k).1 _)

lemma Valid.floor_le (hh : Valid h) (B : ℕ) (i : Fin n) :
    floorPrice n h ≤ weight B h i :=
  Finset.prod_le_prod₀ (fun k _ => (pow_pos (hh k).1 _).le)
    (fun k _ => pow_le_pow_of_le_one (hh k).1.le (hh k).2 (Nat.sub_le _ _))

lemma Valid.weight_mono (hh : Valid h) (B n : ℕ) : Monotone (weight (n := n) B h) := by
  intro i j hij
  apply Finset.prod_le_prod₀ (fun k _ => (pow_pos (hh k).1 _).le)
  intro k _
  exact pow_le_pow_of_le_one (hh k).1.le (hh k).2
    (Nat.sub_le_sub_left (grid_mono B D k.val (show i.val ≤ j.val from hij)) _)

theorem factors (hp : θ ∈ Box K n) (hh : Valid h) (B : ℕ) :
    Factors K (prices B θ h) := by
  have hθ (i) : 0 < θ i := zero_lt_one.trans (hp.1 i)
  refine ⟨fun i => mul_pos (hθ i) (hh.weight_pos B i),?_⟩
  intro i j hij
  rw [prices,← mul_assoc]
  exact (mul_lt_mul_of_pos_right (hp.2 i j hij) (hh.weight_pos B i)).trans_le
    (mul_le_mul_of_nonneg_left (hh.weight_mono B n hij.le) (hθ j).le)

lemma floor_le_price (hp : θ ∈ Box K n) (hh : Valid h) (B : ℕ) (i : Fin n) :
    floorPrice n h ≤ prices B θ h i :=
  (hh.floor_le B i).trans (le_mul_of_one_le_left (hh.weight_pos B i).le (hp.1 i).le)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {u : E → Times D} {q : E → Times n}

lemma component {p : E → Times n} (hp : AnalyticAt ℝ p x) (r : Fin n) :
    AnalyticAt ℝ (fun z => p z r) x :=
  ((ContinuousLinearMap.proj r : Times n →L[ℝ] ℝ).analyticAt _).comp hp

lemma floor_analytic (hu : AnalyticAt ℝ u x) (n : ℕ) :
    AnalyticAt ℝ (fun z => floorPrice n (u z)) x :=
  Finset.analyticAt_fun_prod _ (fun k _ => (component hu k).fun_pow n)

lemma weight_analytic (hu : AnalyticAt ℝ u x) (B : ℕ) (i : Fin n) :
    AnalyticAt ℝ (fun z => weight B (u z) i) x :=
  Finset.analyticAt_fun_prod _ (fun k _ => (component hu k).fun_pow (power B i k))

lemma price_analytic (hq : AnalyticAt ℝ q x) (hu : AnalyticAt ℝ u x) (B : ℕ) :
    AnalyticAt ℝ (fun z => prices B (q z) (u z)) x :=
  AnalyticAt.pi (fun i => (component hq i).fun_mul (weight_analytic hu B i))

end Hierarchy
end STLC3
