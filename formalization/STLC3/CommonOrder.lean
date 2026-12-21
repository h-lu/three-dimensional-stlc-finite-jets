/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Families
public import STLC3.JetWords
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
variable {m n k : ℕ} {X : System m} {ι E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A single positive order works for all members of a finite family. -/
theorem common_order (f : ι → State) (s : Finset ι) (h : ∀ i ∈ s, X.WordCone (f i)) :
    ∃ k : ℕ, 0 < k ∧ ∀ i ∈ s, X.AtOrder k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨k,hk,hk'⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    obtain ⟨n,hn,hn'⟩ := h i (Finset.mem_insert_self _ _)
    refine ⟨n*k, Nat.mul_pos hn hk, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj'
    · rw [Nat.mul_comm]
      exact hn'.mul hk
    · exact (hk' j hj').mul hn

lemma FamilyOrder.sum (f : ι → E → State) (s : Finset ι)
    (h : ∀ i ∈ s, X.FamilyOrder k (f i)) :
    X.FamilyOrder k (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact X.familyOrder_zero k
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma FamilyOrder.coord {v : State} (hp : X.AtOrder k v) (hn : X.AtOrder k (-v))
    (hk : 0 < k) {f : E → ℝ} (hf : AnalyticAt ℝ f 0) :
    X.FamilyOrder k (fun y => f y • v) := by
  let B := 1 + |f 0|
  have hb : 0 < B := by unfold B; positivity
  have hc : 0 < B + f 0 := by unfold B; linarith [neg_le_abs (f 0)]
  have h := (hp.vary hk (analyticAt_const.fun_add hf) hc).add
    (hn.vary hk (c := fun _ : E => B) analyticAt_const hb)
  simpa only [add_smul, smul_neg, add_right_comm (B • v) _ (-(B • v)), add_neg_cancel, zero_add] using h

/-- Choose k before choosing the analytic family to realize. Every positive
multiple of k is available, with the same parameter space. -/
theorem familyOrder_linear_jet [FiniteDimensional ℝ H] (L : H →L[ℝ] State)
    (h : ∀ x, X.WordCone (L x)) :
    ∃ k : ℕ, 0 < k ∧ ∀ Y : System m, X.SameJet Y k →
      ∀ n : ℕ, 0 < n → ∀ f : E → H, AnalyticAt ℝ f 0 →
      Y.FamilyOrder (n*k) (fun y => L (f y)) := by
  let b := Module.finBasis ℝ H
  let v := fun p : Fin (Module.finrank ℝ H) × Bool => L (if p.2 then b p.1 else - b p.1)
  obtain ⟨k,hk,he⟩ := common_order (X := X) v Finset.univ (fun i _ => h _)
  refine ⟨k,hk,?_⟩
  intro Y hy n hn f hf
  let g := fun i y => (b.coord i) (f y) • L (b i)
  have heq : (fun y => L (f y)) = fun y => ∑ i, g i y := by
    funext y
    simpa only [g, map_sum, map_smul, Module.Basis.coord_apply] using congrArg L (b.sum_repr (f y)).symm
  rw [heq]
  apply FamilyOrder.sum
  intro i _
  have hp : Y.AtOrder (n*k) (L (b i)) :=
    (hy.atOrder le_rfl (he (i,true) (Finset.mem_univ _))).mul hn
  have hm : Y.AtOrder (n*k) (-L (b i)) := by
    simpa [v] using (hy.atOrder le_rfl (he (i,false) (Finset.mem_univ _))).mul hn
  exact FamilyOrder.coord hp hm (Nat.mul_pos hn hk)
    ((LinearMap.toContinuousLinearMap (b.coord i)).analyticAt _ |>.comp hf)


lemma SameJet.refl (X : System m) (n : ℕ) : X.SameJet X n :=
  fun _ _ => ⟨rfl, fun _ => rfl⟩

theorem familyOrder_linear [FiniteDimensional ℝ H] (L : H →L[ℝ] State)
    (h : ∀ x, X.WordCone (L x)) :
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, 0 < n → ∀ f : E → H, AnalyticAt ℝ f 0 →
      X.FamilyOrder (n*k) (fun y => L (f y)) := by
  obtain ⟨k,hk,he⟩ := familyOrder_linear_jet (E := E) L h
  exact ⟨k,hk,he X (SameJet.refl _ _)⟩

end System
end STLC3
