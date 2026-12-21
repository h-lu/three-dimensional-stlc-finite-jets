/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WordStationary
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Times
open PrefixForm

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : ℝ → Times n} {H : ℝ × Times n → V}

def increment (g : ℕ → V) (j : Fin n) := g (j.val+1) - g j.val

omit [NormedSpace ℝ V] in
lemma telescope (g : ℕ → V) (i : Fin n) :
    g (i.val+1) = g 0 + before (increment g) i := by
  let v := fun k => g (min k (i.val+1))
  have he : before (increment g) i = ∑ j : Fin n, (v (j.val+1) - v j.val) := by
    apply Finset.sum_congr rfl
    intro j _
    split
    · next h =>
      have h₁ : j.val+1 ≤ i.val+1 := Nat.succ_le_succ h
      simp only [v,min_eq_left h₁,min_eq_left (show j.val ≤ i.val+1 by omega),increment]
    · next h =>
      simp only [v,min_eq_right (show i.val+1 ≤ j.val by omega),
        min_eq_right (show i.val+1 ≤ j.val+1 by omega),sub_self]
  rw [he,Fin.sum_univ_eq_sum_range (fun k => v (k+1)-v k),Finset.sum_range_sub]
  simp [v]

lemma last_change (j : Fin n) (t : Times n) :
    ‖last (j.val+1) t - last j.val t‖ ≤ |t j| := by
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
  intro k
  by_cases h : j = k
  · simp [h,last]
  rcases lt_or_gt_of_ne h with h|h
  · simp [last,h.le,show j.val+1 ≤ k.val from h,abs_nonneg]
  simp [last,show ¬j.val ≤ k.val by omega,show ¬j.val+1 ≤ k.val by omega,abs_nonneg]

def atCut (H : ℝ × Times n → V) (u : ℝ → Times n) (s : ℝ) (k : ℕ) :=
  H (s,last k (u s))

lemma last_limit (hu : AnalyticAt ℝ u 0) (hu₀ : u 0 = 0) (k : ℕ) :
    Tendsto (fun s => (s,last k (u s))) (𝓝 (0:ℝ)) (𝓝 0) := by
  have ht := ((last_analytic k _).comp hu).continuousAt.tendsto
  simp only [Function.comp_apply,hu₀,last_zero] at ht
  exact tendsto_id.prodMk_nhds ht

lemma step_bounds [CompleteSpace V] (hu : AnalyticAt ℝ u 0) (hu₀ : u 0 = 0)
    (h : AnalyticAt ℝ H 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝 (0:ℝ), ∀ j : Fin n,
      ‖atCut H u s (j.val+1)‖ ≤ C ∧ ‖increment (atCut H u s) j‖ ≤ C * |u s j| := by
  obtain ⟨k,S,hS,hk⟩ := h.contDiffAt.exists_lipschitzOnWith
  let C : ℝ := max (‖H 0‖+1) k
  have h₁ : (k:ℝ) ≤ C := le_max_right _ _
  have h₂ : ‖H 0‖ < C := (lt_add_one _).trans_le (le_max_left _ _)
  refine ⟨C,k.coe_nonneg.trans h₁,eventually_all.mpr ?_⟩
  intro j
  have hp := last_limit hu hu₀ (j.val+1)
  filter_upwards [hp.eventually (eventually_mem_set.mpr hS),
    (last_limit hu hu₀ j.val).eventually (eventually_mem_set.mpr hS),
    (h.continuousAt.tendsto.comp hp).norm.eventually_le_const h₂] with s hs hs' hh
  refine ⟨hh,(lipschitzOnWith_iff_norm_sub_le.mp hk hs hs').trans ?_⟩
  apply mul_le_mul h₁ _ (norm_nonneg _) (k.coe_nonneg.trans h₁)
  rw [Prod.norm_def]
  simp only [Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero]
  exact max_le (abs_nonneg _) (last_change j _)

end Times
end STLC3
