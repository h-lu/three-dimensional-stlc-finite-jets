/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MovingCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K)


def reduced (s : ℝ) (h : f.moving.Regular i X (f.center s)) :=
  (show Ready i X (f.dur s,f.start s) from h.good).data F (f.L s) (f.speed s)

lemma reduced_standard (s : ℝ) (h : f.moving.Regular i X (f.center s)) :
    Standard (f.reduced s h) := ⟨rfl,fun _ => rfl⟩

lemma part_reduced (s : ℝ) (h : f.moving.Regular i X (f.center s)) (j : Fin n) :
    ((f.extended s h).part j).2 = (f.reduced s h).part j := by
  simp only [Data.part,PrefixForm.before,Prod.snd_add,Prod.snd_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  split <;> rfl

variable {α : Type*} [LinearOrder α] {f}
    {h : f.moving.Regular i X (f.center s)} {A : Pairs α (Fin n)}

lemma vector_reduced (A : Pairs α (Fin n)) (a : α) :
    (A.vector (f.extended s h) a).2 = A.vector (f.reduced s h) a := by
  simp only [Pairs.vector,Data.variation,Prod.snd_add,Prod.smul_snd,part_reduced]
  rfl

lemma combine_reduced [Fintype α] (A : Pairs α (Fin n)) (x : EuclideanSpace ℝ α) :
    (A.combine (f.extended s h) x).2 = A.combine (f.reduced s h) x := by
  simp only [Pairs.combine_apply,Prod.snd_sum,Prod.smul_snd,vector_reduced]

def restrict (f : Family B D F i X univ K) (s : ℝ) :
    (ℝ × Times n) →L[ℝ] ℝ × Plane :=
  (ContinuousLinearMap.fst ℝ _ _).prod (F.horizontalDeriv f.surface (f.center s))

lemma restrict_horizontal {v : ℝ × Times n} (h : f.moving.Regular i X (f.center s))
    (hv : f.restrict s v = 0) :
    v.1 = 0 ∧ F.horizontalDeriv (endpoint i X (f.start s)) (f.dur s) v.2 = 0 := by
  have he : v.1 = 0 := congrArg Prod.fst hv
  have ht : F.P ((f.extended s h).D v) = 0 := congrArg Prod.snd hv
  rw [show v = (0,v.2) by exact Prod.ext he rfl,f.extended_first] at ht
  exact ⟨he,ht⟩

lemma restrict_hessian {v : ℝ × Times n} (h : f.moving.Regular i X (f.center s))
    (hv : f.restrict s v = 0) :
    (f.extended s h).H v v =
      F.H (f.L s) (endpoint i X (f.start s)) (f.dur s) v.2 v.2 := by
  have he := (restrict_horizontal h hv).1
  exact (congrArg (fun u => (f.extended s h).H u u)
    (show v = (0,v.2) from Prod.ext he rfl)).trans (f.extended_second s h _ _)

end Hierarchy.Family
end STLC3
