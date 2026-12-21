/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MixedBounds
public import STLC3.ProfileLift
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion
namespace Profile

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {v : ι → Input m} {X : System m} {p : E} {K : Set E}
    {f g : ι → E × ℝ → ℝ}

def sample (F : E × ℝ → ℝ) (p : E) : C(UnitTime,ℝ) := by
  classical
  exact if h : Continuous (fun t : UnitTime => F (p,t.val)) then ⟨_,h⟩ else 0

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
lemma sample_eq {F : E × ℝ → ℝ} {z : C(UnitTime,ℝ)} (h : ∀ t : UnitTime, z t = F (p,t.val)) :
    sample F p = z := by
  have hc : Continuous (fun t : UnitTime => F (p,t.val)) := by
    simpa only [show (fun t : UnitTime => F (p,t.val)) = z from (funext h).symm] using z.continuous
  rw [sample,dite_eq_left hc]
  exact ContinuousMap.ext fun t => (h t).symm

lemma sample_analytic {F : E × ℝ → ℝ} (h : ∀ t : UnitTime, AnalyticAt ℝ F (p,t.val)) :
    AnalyticAt ℝ (sample F) p ∧
      ∀ᶠ x in 𝓝 p, ∀ s : UnitTime, sample F x s = F (x,s.val) := by
  obtain ⟨W,hW,he⟩ := Superposition.profile h
  constructor
  · exact hW.congr (he.mono fun x hx => (sample_eq hx).symm)
  filter_upwards [he] with x hx t
  rw [sample_eq hx,hx]

def Regular (f : ι → E × ℝ → ℝ) (p : E) :=
  ∀ i, ∀ t : UnitTime, AnalyticAt ℝ (f i) (p,t.val)

def square (f : ι → E × ℝ → ℝ) (p : E) : Coeff ι :=
  fun i => sample (f i) p ^ 2

omit [Fintype ι] [NormedSpace ℝ E] [NormedAddCommGroup E] in
lemma nonnegative (f : ι → E × ℝ → ℝ) (p : E) : Nonnegative (square f p) := by
  intro i t
  rw [square,ContinuousMap.pow_apply]
  exact sq_nonneg _

lemma Regular.analytic (h : Regular f p) : AnalyticAt ℝ (square f) p :=
  AnalyticAt.pi (f := fun i x => sample (f i) x ^ 2) fun i =>
    (sample_analytic (h i)).1.pow 2

lemma Regular.eq (h : Regular f p) :
    ∀ᶠ x in 𝓝 p, ∀ i, ∀ s : UnitTime, square f x i s = f i (x,s.val)^2 := by
  filter_upwards [eventually_all.mpr fun i => (sample_analytic (h i)).2] with x hx i t
  rw [square,ContinuousMap.pow_apply,hx]

lemma uniform_parts (hK : IsCompact K) (hf : ∀ p ∈ K, Regular f p)
    (hg : ∀ p ∈ K, Regular g p)
    (hs : ∀ i, X.velocity (v i) 0 = 0 ∨ ∀ p ∈ K, ∀ s : UnitTime, f i (p,s.val) = 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ p ∈ K, ∀ ρ : ℝ, |ρ| ≤ 1 →
      Parts X v A (square f p) (ρ^2 • square g p) := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (f := square f) (fun p hp => (hf p hp).analytic.continuousAt.continuousWithinAt)
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn
    (f := square g) (fun p hp => (hg p hp).analytic.continuousAt.continuousWithinAt)
  refine ⟨max 1 (max B D),by positivity,?_⟩
  intro p hp ρ hρ
  refine ⟨?_,le_max_of_le_right (le_max_of_le_left (hB p hp)),?_⟩
  · intro i
    rcases hs i with hi|hi
    · exact Or.inl hi
    right
    ext s
    rw [(hf p hp).eq.self_of_nhds i s,hi p hp]
    simp
  rw [norm_smul,Real.norm_eq_abs,abs_pow]
  exact le_max_of_le_right (le_max_of_le_right
    ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hρ)).trans (hD p hp)))

end Profile
end Motion
end STLC3
