/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Directions
public import STLC3.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace System
variable {m k : ℕ} {X : System m} {v : State}

lemma AtRate.sum {ι : Type*} {f : ι → State} (s : Finset ι) (h : ∀ i ∈ s, X.AtRate k (f i)) :
    X.AtRate k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using X.atRate_zero k
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma AtRate.signed_smul (h : X.AtRate k v) (h' : X.AtRate k (-v)) (a : ℝ) :
    X.AtRate (k+1) (a • v) := by
  rcases le_total 0 a with ha|ha
  · exact h.smul ha
  · simpa using h'.smul (neg_nonneg.mpr ha)

theorem rate_range (P : State →ₗ[ℝ] State) (h : ∀ x, X.Direction (P x)) :
    ∃ n : ℕ, 0 < n ∧ ∀ x, X.AtRate n (P x) := by
  choose k _ hk using fun i => h (axis i)
  choose l _ hl using fun i => h (-axis i)
  obtain ⟨K, hK⟩ := Finite.bddAbove_range (fun i => max (k i) (l i))
  refine ⟨K+1, Nat.succ_pos K, ?_⟩
  intro x
  have he : ∑ i, x i • axis i = x := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  rw [← he, map_sum]
  apply AtRate.sum
  intro i _
  have hm : max (k i) (l i) ≤ K := hK ⟨i, rfl⟩
  have h₁ := (hk i).mono ((le_max_left _ _).trans hm)
  have h₂ := (hl i).mono ((le_max_right _ _).trans hm)
  rw [map_neg] at h₂
  rw [map_smul]
  exact h₁.signed_smul h₂ _

theorem rate_full (h : ∀ v, X.Direction v) :
    ∃ k : ℕ, 0 < k ∧ ∀ v, X.AtRate k v :=
  rate_range LinearMap.id h

/-- A single order on the whole half-space. -/
theorem rate_halfspace (L : State →ₗ[ℝ] ℝ) (e : State) (he : L e = 1)
    (h : ∀ x, L x = 0 → X.Direction x) (hv : X.Direction e) :
    ∃ k : ℕ, 0 < k ∧ ∀ v, 0 ≤ L v → X.AtRate k v := by
  let P : State →ₗ[ℝ] State := LinearMap.id - L.smulRight e
  have hp (x) : P x = x - L x • e := rfl
  obtain ⟨k, hk, hP⟩ := rate_range P (fun x => h _ (by simp [hp, he]))
  obtain ⟨l, _, hl⟩ := hv
  refine ⟨max k (l+1), hk.trans_le (le_max_left _ _), ?_⟩
  intro x hx
  have hh := ((hP x).mono (le_max_left k (l+1))).add ((hl.smul hx).mono (le_max_right k (l+1)))
  simpa [hp] using hh

/-- Compactness is used on directions, never to replace a reachable set by its
closure. The resulting time threshold is common to every vector in S. -/
theorem uniform_rate {S : Set State} (hS : IsCompact S) (h : ∀ v ∈ S, X.AtRate k v)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ v ∈ S, ∀ d : ℝ, 0 ≤ d → d ≤ t^k →
      ∃ q ∈ X.reachable (ε*t), ‖q - d • v‖ ≤ ε*d := by
  let P := fun (t : ℝ) (v : State) => 0 < t → ∀ d, 0 ≤ d → d ≤ t^k →
      ∃ q ∈ X.reachable (ε*t), ‖q - d • v‖ ≤ ε*d
  have hP (v : State) (hv : v ∈ S) : ∀ᶠ z in 𝓝 ((0:ℝ),v), P z.1 z.2 := by
    have he := eventually_nhdsWithin_iff.mp (h v hv (ε/2) (half_pos hε))
    have hnear : ∀ᶠ w in 𝓝 v, ‖v - w‖ < ε/2 := by
      simpa only [mem_ball, dist_comm, dist_eq_norm] using
        (eventually_mem_set.mpr (ball_mem_nhds v (half_pos hε)))
    filter_upwards [he.prodMk_nhds hnear] with z hz
    intro ht d hd hd'
    obtain ⟨q, hq, heq⟩ := hz.1 ht _ hd hd'
    refine ⟨q, X.reachable_mono (mul_le_mul_of_nonneg_right (half_lt_self hε).le ht.le) hq, ?_⟩
    apply (norm_sub_le_norm_sub_add_norm_sub _ (d • v) _).trans
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hd]
    nlinarith [mul_le_mul_of_nonneg_left hz.2.le hd]
  filter_upwards [(hS.eventually_forall_of_forall_eventually hP).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hpos
  exact fun v hv => ht v hv hpos

end System
end STLC3
