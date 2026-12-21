/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ParallelPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
variable {m : ℕ} {i j : Label m} {X : System m} {v w : Input m} {a b c : ℝ}

lemma interpolate (hv : InCube v) (hw : InCube w) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a+b = 1) : InCube (a • v + b • w) := by
  intro i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  linarith [mul_le_mul_of_nonneg_left (hv i) ha,mul_le_mul_of_nonneg_left (hw i) hb]

lemma interpolate_velocity (X : System m) (v w : Input m) (h : a+b = 1) (x : State) :
    X.velocity (a • v + b • w) x = a • X.velocity v x + b • X.velocity w x := by
  simp only [velocity,Pi.add_apply,Pi.smul_apply,smul_eq_mul,smul_add,Finset.smul_sum,
    smul_smul,add_smul,Finset.sum_add_distrib]
  rw [add_add_add_comm (a • X.drift x),← add_smul,h,one_smul]

def Cancels (X : System m) (i j : Label m) (v : Input m) :=
  InCube v ∧ X.velocity v 0 = 0 ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b = 1 ∧
    ∀ x, X.velocity v x = a • X.vertex i x + b • X.vertex j x

lemma cancels_of (hc : 0 < c) (he : X.vertex j 0 = -c • X.vertex i 0) :
    ∃ v, X.Cancels i j v := by
  let a := c/(1+c)
  let b := 1/(1+c)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have h : a+b = 1 := by unfold a b; rw [← add_div,add_comm c,div_self (by positivity)]
  let v := a • corner i + b • corner j
  have hh (x : State) : X.velocity v x = a • X.vertex i x + b • X.vertex j x :=
    X.interpolate_velocity (corner i) (corner j) h x
  refine ⟨v,interpolate (corner_cube _) (corner_cube _) ha.le hb.le h,?_,a,b,ha,hb,h,hh⟩
  rw [hh,he,smul_smul,← add_smul,show a+b*(-c) = 0 by unfold a b; ring,zero_smul]

/-- One fixed choice for each ordered pair of vertices, independent of
any later trajectory or price data. Only zero-speed choices are used. -/
def brake (X : System m) (i j : Label m) : Input m := by
  classical
  exact if h : ∃ v, X.Cancels i j v then h.choose else corner i

lemma brake_valid (h : ∃ v, X.Cancels i j v) : X.Cancels i j (X.brake i j) := by
  rw [brake,dite_eq_left h]
  exact h.choose_spec

def still (X : System m) : Set (Input m) :=
  {v | (v ∈ range (corner (m := m)) ∪ range (Function.uncurry X.brake)) ∧
    InCube v ∧ X.velocity v 0 = 0}

instance (X : System m) : Finite ↥X.still :=
  ((Set.finite_range (corner (m := m)) |>.union (Set.finite_range (Function.uncurry X.brake))).subset
    (show X.still ⊆ _ from fun _ h => h.1)).to_subtype

lemma still_corner (h : X.vertex i 0 = 0) : corner i ∈ X.still :=
  ⟨Or.inl ⟨i,rfl⟩,corner_cube i,h⟩

lemma Cancels.still (h : X.Cancels i j (X.brake i j)) : X.brake i j ∈ X.still :=
  ⟨Or.inr ⟨(i,j),rfl⟩,h.1,h.2.1⟩

end System
end STLC3
