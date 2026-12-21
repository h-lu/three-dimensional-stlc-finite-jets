/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TimeVariation
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace SecondOrder

open Module

lemma codim_kernel {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module ℝ A] [Module ℝ B] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (f : A →ₗ[ℝ] B) : finrank ℝ A ≤ finrank ℝ f.ker + finrank ℝ B := by
  rw [← f.finrank_range_add_finrank_ker,add_comm]
  exact Nat.add_le_add_left f.range.finrank_le _

lemma rank_plane_dual : finrank ℝ (Plane →L[ℝ] ℝ) = 2 := by
  have he := (InnerProductSpace.toDual ℝ Plane).toLinearEquiv.finrank_eq
  exact he.symm.trans (by simp [Plane])

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J] [FiniteDimensional ℝ J]

def seven (q : J →L[ℝ] State) (p : J →L[ℝ] (Plane →L[ℝ] ℝ))
    (y : J →L[ℝ] Plane) :=
  LinearMap.ker (q.prod (p.prod y)).toLinearMap

omit [FiniteDimensional ℝ J] in
lemma mem_seven {q : J →L[ℝ] State} {p : J →L[ℝ] (Plane →L[ℝ] ℝ)}
    {y : J →L[ℝ] Plane} {w : J} :
    w ∈ seven q p y ↔ q w = 0 ∧ p w = 0 ∧ y w = 0 := by
  change (q w,p w,y w) = (0,0,0) ↔ _
  simp

lemma rank_seven (q : J →L[ℝ] State) (p : J →L[ℝ] (Plane →L[ℝ] ℝ))
    (y : J →L[ℝ] Plane) : finrank ℝ J ≤ finrank ℝ (seven q p y) + 7 := by
  have h := codim_kernel (q.prod (p.prod y)).toLinearMap
  rw [finrank_prod,finrank_prod,rank_plane_dual,show finrank ℝ State = 3 by simp [State],
    show finrank ℝ Plane = 2 by simp [Plane]] at h
  exact h

lemma inner_project (G : Submodule ℝ J) (x : J) :
    inner ℝ (G.starProjection x) x = ‖G.starProjection x‖^2 := by
  have hw := Submodule.starProjection_eq_self_iff.mpr (G.starProjection_apply_mem x)
  rw [← real_inner_self_eq_norm_sq,← G.inner_starProjection_left_eq_right (G.starProjection x) x,
    hw]

/-- The lower bound follows by testing the quadratic form on D v + A w,
with w the projection of the selected coordinates. -/
theorem projected_lower (H : E →L[ℝ] E →L[ℝ] ℝ) (A : J →L[ℝ] E)
    (select : E → J) (K : Submodule ℝ E) (G : Submodule ℝ J) {l D : ℝ}
    (hl : 0 < l) (hD : 0 < D)
    (hs : ∀ v w, H v w = H w v)
    (hp : ∀ v ∈ K, 0 ≤ H v v)
    (ha : ∀ w ∈ G, A w ∈ K)
    (hi : ∀ w ∈ G, ∀ v ∈ K, H (A w) v = -l * inner ℝ w (select v))
    (hb : ∀ w ∈ G, ‖select (A w)‖ ≤ D*‖w‖) :
    ∀ v ∈ K, l * ‖G.starProjection (select v)‖^2 ≤ D * H v v := by
  intro v hv
  let w := G.starProjection (select v)
  have hw : w ∈ G := G.starProjection_apply_mem _
  have hx := hp _ (K.add_mem (K.smul_mem D hv) (ha w hw))
  have hy : H (A w) v = -l * ‖w‖^2 := (hi w hw v hv).trans (by rw [inner_project G (select v)])
  have hz : H (A w) (A w) ≤ l * D * ‖w‖^2 := by
    rw [hi w hw _ (ha w hw),neg_mul,← mul_neg]
    have hh := neg_le_abs (inner ℝ w (select (A w)))
    refine (mul_le_mul_of_nonneg_left (hh.trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hb w hw) (norm_nonneg _)))) hl.le).trans_eq ?_
    ring
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,
    hs v (A w),hy] at hx
  apply (mul_le_mul_iff_right₀ hD).mp
  change D * (l * ‖w‖^2) ≤ _
  linarith

end SecondOrder
end STLC3
