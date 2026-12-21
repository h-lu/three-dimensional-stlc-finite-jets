/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WordUpper
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace SecondOrder
open Module

variable {E F J : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup J] [Module ℝ J] [FiniteDimensional ℝ J]

theorem exists_null (T : E →ₗ[ℝ] F) (hn : finrank ℝ F < finrank ℝ E) :
    ∃ x, x ≠ 0 ∧ T x = 0 := by
  have hk : T.ker ≠ ⊥ := fun h =>
    hn.not_ge (LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h))
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  exact ⟨x,hx',hx⟩

theorem exists_restricted (T : E →ₗ[ℝ] F) (R : E →ₗ[ℝ] J) (G : Submodule ℝ J)
    {d : ℕ} (hG : finrank ℝ J ≤ finrank ℝ G + d)
    (hn : finrank ℝ F + d < finrank ℝ E) :
    ∃ x, x ≠ 0 ∧ T x = 0 ∧ R x ∈ G := by
  have he := G.finrank_quotient_add_finrank
  have hd : finrank ℝ (F × (J ⧸ G)) < finrank ℝ E := by
    rw [finrank_prod]
    omega
  obtain ⟨x,hx,hx'⟩ := exists_null (T.prod (G.mkQ.comp R)) hd
  exact ⟨x,hx,congrArg Prod.fst hx',
    (Submodule.Quotient.mk_eq_zero G).mp (congrArg Prod.snd hx')⟩

end SecondOrder

namespace Hinge
variable {α : Type*} [Fintype α] {A : α → ℝ} {b : ℝ} {x : EuclideanSpace ℝ α}

lemma norm_sq (x : EuclideanSpace ℝ α) : ‖x‖^2 = ∑ a, x a ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]

lemma sum_diag_le (ha : ∀ a, A a ≤ b) (x : EuclideanSpace ℝ α) :
    ∑ a, (x a)^2 * A a ≤ b * ‖x‖^2 := by
  rw [norm_sq,mul_comm,Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ha a) (sq_nonneg _)

lemma sum_diag_lt (ha : ∀ a, A a < b) (hx : x ≠ 0) :
    ∑ a, (x a)^2 * A a < b * ‖x‖^2 := by
  have hn : ∃ a, x a ≠ 0 := by
    by_contra! he
    exact hx (by ext; simp [he])
  obtain ⟨a,ha'⟩ := hn
  rw [norm_sq,mul_comm,Finset.sum_mul]
  exact Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (ha k).le (sq_nonneg _))
    ⟨a,Finset.mem_univ _,mul_lt_mul_of_pos_left (ha a) (sq_pos_of_ne_zero ha')⟩

/-- A diagonal upper estimate on a quadratic form nonnegative on a
low-codimension kernel forces a large diagonal entry. -/
theorem weak_diagonal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
    (H : V →L[ℝ] V →L[ℝ] ℝ) (T : V →L[ℝ] J) (M : EuclideanSpace ℝ α →L[ℝ] V)
    (hn : Module.finrank ℝ J < Fintype.card α)
    (hp : ∀ x, T (M x) = 0 → 0 ≤ H (M x) (M x))
    (hu : ∀ x : EuclideanSpace ℝ α,
      H (M x) (M x) ≤ (∑ a, (x a)^2 * A a) + b * ‖x‖^2) :
    ∃ a, -b ≤ A a := by
  obtain ⟨x,hx,he⟩ := SecondOrder.exists_null (T.comp M).toLinearMap
    (by rwa [finrank_euclideanSpace])
  by_contra! ha
  have hh := (hp x he).trans (hu x)
  linarith [sum_diag_lt ha hx]


theorem strict_diagonal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} {c L B : ℝ} (H : V →L[ℝ] V →L[ℝ] ℝ)
    (T : V →L[ℝ] J) (M : EuclideanSpace ℝ α →L[ℝ] V) (R : V →L[ℝ] E)
    (G : Submodule ℝ E) (hG : Module.finrank ℝ E ≤ Module.finrank ℝ G + d)
    (hn : Module.finrank ℝ J + d < Fintype.card α)
    (hc : 0 ≤ c) (hL : 0 ≤ L) (hg : b + B < L * c^2)
    (hr : ∀ x, c * ‖x‖ ≤ ‖R (M x)‖)
    (hp : ∀ x, T (M x) = 0 → L * ‖G.starProjection (R (M x))‖^2 ≤ H (M x) (M x))
    (hu : ∀ x : EuclideanSpace ℝ α,
      H (M x) (M x) ≤ (∑ a, (x a)^2 * A a) + b * ‖x‖^2) :
    ∃ a, B < A a := by
  obtain ⟨x,hx,he,hx'⟩ := SecondOrder.exists_restricted (T.comp M).toLinearMap
    (R.comp M).toLinearMap G hG (by rwa [finrank_euclideanSpace])
  by_contra! ha
  have hh := (hp x he).trans (hu x)
  rw [Submodule.starProjection_eq_self_iff.mpr (show R (M x) ∈ G from hx')] at hh
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg hc (norm_nonneg _)) (hr x) 2) hL
  have h₂ := mul_lt_mul_of_pos_right hg (sq_pos_of_pos (norm_pos_iff.mpr hx))
  rw [mul_pow] at h₁
  linarith only [h₁,h₂,hh,sum_diag_le ha x]

end Hinge
end STLC3
