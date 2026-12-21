/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Bounds
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The finite vertex family of §2

Labels remember their signs even if several resulting fields coincide. The
empty input type gives one label and its weight is the empty product.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

abbrev Label (m : ℕ) := Fin m → Bool
variable {m : ℕ} {v : Input m} {θ : Label m → ℝ}

def sign (b : Bool) : ℝ := if b then 1 else -1

def corner (σ : Label m) : Input m := fun j => sign (σ j)

lemma corner_cube (σ : Label m) : InCube (corner σ) := by
  intro j
  unfold corner sign
  split <;> simp

def weight (v : Input m) (σ : Label m) := ∏ j, (1 + sign (σ j) * v j) / 2

structure Simplex (θ : Label m → ℝ) : Prop where
  nonneg : ∀ σ, 0 ≤ θ σ
  sum : ∑ σ, θ σ = 1

lemma weight_simplex (hv : InCube v) : Simplex (weight v) := by
  constructor
  · intro σ
    refine Finset.prod_nonneg (fun i _ => ?_)
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hv i)
    unfold sign
    split <;> linarith
  · have h (j : Fin m) : ∑ b : Bool, (1 + sign b * v j) / 2 = 1 := by
      rw [Fintype.sum_bool]
      simp [sign]
      ring
    rw [← show (∏ _ : Fin m, (1:ℝ)) = 1 by simp]
    unfold weight
    rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun j b => (1 + sign b * v j) / 2)]
    simp only [h]

def barycenter (θ : Label m → ℝ) : Input m := fun i => ∑ σ, θ σ * corner σ i

lemma Simplex.inCube (h : Simplex θ) : InCube (barycenter θ) := by
  intro i
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (s := Finset.univ) (g := θ) ?_).trans h.sum.le
  intro σ _
  rw [abs_mul, abs_of_nonneg (h.nonneg σ)]
  exact mul_le_of_le_one_right (h.nonneg σ) (corner_cube σ i)

lemma barycenter_weight (v : Input m) : barycenter (weight v) = v := by
  funext i
  let a := fun j (b : Bool) => (1 + sign b * v j) / 2
  let g := fun j b => a j b * (if i = j then sign b else 1)
  have hs (j : Fin m) : ∑ b, g j b = if i = j then v j else 1 := by
    rw [Fintype.sum_bool]
    by_cases h : i = j <;> simp [g, a, sign, h] <;> ring
  calc
    _ = ∑ σ : Label m, ∏ j, g j (σ j) := by
      unfold barycenter
      apply Finset.sum_congr rfl
      intro σ _
      simp only [g, Finset.prod_mul_distrib, Fintype.prod_ite_eq i (fun j => sign (σ j))]
      rfl
    _ = ∏ j, ∑ b, g j b := (Fintype.prod_sum (κ := fun _ => Bool) g).symm
    _ = v i := by simp only [hs, Fintype.prod_ite_eq i v]

lemma weight_aemeasurable {u : Control m} {T : ℝ} (hu : Admissible u T) (σ : Label m) :
    AEMeasurable (fun t => weight (u t) σ) (volume.restrict (Icc 0 T)) := by
  have h : Continuous (fun v : Input m => weight v σ) := by unfold weight; fun_prop
  exact h.measurable.comp_aemeasurable hu.1

lemma admissible_barycenter {w : ℝ → Label m → ℝ} {T : ℝ}
    (hm : ∀ σ, AEMeasurable (fun t => w t σ) (volume.restrict (Icc 0 T)))
    (hw : ∀ t ∈ Icc 0 T, Simplex (w t)) :
    Admissible (fun t => barycenter (w t)) T := by
  refine ⟨AEMeasurable.of_eval (fun j => ?_), fun t ht => (hw t ht).inCube⟩
  exact Finset.aemeasurable_fun_sum _ (fun σ _ => (hm σ).mul aemeasurable_const)

namespace System

def vertex (X : System m) (σ : Label m) : Field := X.velocity (corner σ)

theorem vertex_sum (X : System m) (h : Simplex θ) (q : State) :
    ∑ σ, θ σ • X.vertex σ q = X.velocity (barycenter θ) q := by
  simp only [vertex, velocity, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, h.sum,
    one_smul]
  congr 1
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [barycenter, Finset.sum_smul]

theorem velocity_eq_vertices (X : System m) (hv : InCube v) (q : State) :
    X.velocity v q = ∑ σ, weight v σ • X.vertex σ q := by
  rw [X.vertex_sum (weight_simplex hv), barycenter_weight]

end System
end STLC3
