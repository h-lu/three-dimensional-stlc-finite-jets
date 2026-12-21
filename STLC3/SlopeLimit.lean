/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UniformLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {S : Set ℝ} {f : ℝ → ℝ} {a b c K : ℝ}

def SecantBound (f : ℝ → ℝ) (S : Set ℝ) (K : ℝ) :=
  ∀ x ∈ S, ∀ y ∈ S, |f x-f y| ≤ K*|x-y|

lemma SecantBound.mono {T : Set ℝ} (h : SecantBound f S K) (ht : T ⊆ S) :
    SecantBound f T K := fun _ hx _ hy => h _ (ht hx) _ (ht hy)

lemma SecantBound.continuous (h : SecantBound f S K) (hk : 0 ≤ K) : ContinuousOn f S := by
  apply LipschitzOnWith.continuousOn (K := ⟨K,hk⟩)
  apply LipschitzOnWith.of_dist_le_mul
  simp only [Real.dist_eq]
  exact h

lemma SecantBound.abs (h : SecantBound f S K) (ha : a ∈ slopes f S) : |a| ≤ K := by
  obtain ⟨⟨x,y⟩,hx,hy,hxy,he⟩ := ha
  dsimp only at hx hy hxy he
  have hh := h y hy x hx
  rw [← he,abs_mul,abs_of_pos (sub_pos.mpr hxy)] at hh
  exact le_of_mul_le_mul_right hh (sub_pos.mpr hxy)

lemma slope_bounds (h : SecantBound f (Icc a b) K) (hab : a < b) :
    (slopes f (Icc a b)).Nonempty ∧ BddBelow (slopes f (Icc a b)) ∧
    BddAbove (slopes f (Icc a b)) ∧
    -K ≤ sInf (slopes f (Icc a b)) ∧ sInf (slopes f (Icc a b)) ≤ sSup (slopes f (Icc a b)) ∧
    sSup (slopes f (Icc a b)) ≤ K := by
  have hn : (slopes f (Icc a b)).Nonempty := ⟨(f b-f a)/(b-a),(a,b),
    left_mem_Icc.mpr hab.le,right_mem_Icc.mpr hab.le,hab,div_mul_cancel₀ _ (sub_pos.mpr hab).ne'⟩
  have hl : -K ∈ lowerBounds (slopes f (Icc a b)) := fun _ hx => (abs_le.mp (h.abs hx)).1
  have hu : K ∈ upperBounds (slopes f (Icc a b)) := fun _ hx => (abs_le.mp (h.abs hx)).2
  exact ⟨hn,⟨_,hl⟩,⟨_,hu⟩,le_csInf hn hl,csInf_le_csSup hn ⟨_,hl⟩ ⟨_,hu⟩,csSup_le hn hu⟩

/-- Constancy of the local test for each fixed level implies convergence
of both extremal slopes to the same number. -/
theorem slope_limit {g : ℝ → ℝ → ℝ} {I : ℝ → Set ℝ}
    (hk : 0 ≤ K)
    (hi : ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ a b, a < b ∧ I r = Icc a b)
    (hg : ∀ᶠ r in 𝓝[>] (0:ℝ), SecantBound (g r) (I r) K)
    (hl : Radius.one.known (fun r => sInf (slopes (g r) (I r))))
    (hu : Radius.one.known (fun r => sSup (slopes (g r) (I r))))
    (he : ∀ c, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x ∈ I r, ∀ y ∈ I r,
      Rises (g r) c x ↔ Rises (g r) c y) :
    ∃ a : ℝ, |a| ≤ K ∧
      Tendsto (fun r => sInf (slopes (g r) (I r))) (𝓝[>] (0:ℝ)) (𝓝 a) ∧
      Tendsto (fun r => sSup (slopes (g r) (I r))) (𝓝[>] (0:ℝ)) (𝓝 a) := by
  have hh : ∀ᶠ r in 𝓝[>] (0:ℝ), |sInf (slopes (g r) (I r))| ≤ K ∧
      |sSup (slopes (g r) (I r))| ≤ K ∧ sInf (slopes (g r) (I r)) ≤ sSup (slopes (g r) (I r)) := by
    filter_upwards [hi,hg] with r hi hg
    obtain ⟨a,b,hab,h⟩ := hi
    rw [h] at hg ⊢
    obtain ⟨_,_,_,hl,hlu,hu⟩ := slope_bounds hg hab
    exact ⟨abs_le.mpr ⟨hl,hlu.trans hu⟩,abs_le.mpr ⟨hl.trans hlu,hu⟩,hlu⟩
  obtain ⟨a,ha⟩ := Radius.one.limit hl (hh.mono fun _ hx => hx.1)
  obtain ⟨b,hb⟩ := Radius.one.limit hu (hh.mono fun _ hx => hx.2.1)
  have hab := le_of_tendsto_of_tendsto ha hb (hh.mono fun _ hx => hx.2.2)
  refine ⟨a,le_of_tendsto ha.abs (hh.mono fun _ hx => hx.1),ha,?_⟩
  rcases hab.eq_or_lt with rfl|hab
  · exact hb
  obtain ⟨c,hc,hc'⟩ := exists_between hab
  obtain ⟨r,⟨x,y,hxy,hI⟩,hg,hl,hu,he⟩ := (hi.and (hg.and ((ha.eventually_lt_const hc).and
    ((hb.eventually_const_lt hc').and (he c))))).exists
  rw [hI] at hg hl hu he
  have hn := (slope_bounds hg hxy).1
  obtain ⟨_,h₁,h₂⟩ := exists_lt_of_csInf_lt hn hl
  obtain ⟨_,h₃,h₄⟩ := exists_lt_of_lt_csSup hn hu
  obtain ⟨u,hu',hm⟩ := slope_low ordConnected_Icc (hg.continuous hk) h₁ h₂
  obtain ⟨v,hv',hp⟩ := slope_high ordConnected_Icc (hg.continuous hk) h₃ h₄
  exact (hm ((he u hu' v hv').mpr hp)).elim

end Tame
end STLC3
