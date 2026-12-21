/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LensInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Taylor
open Scale Tame.Preparation
variable {A B : ℝ × ℝ → ℝ} {k : ℕ} {w : ℝ}

lemma tail_near (h : AnalyticAt ℝ A (0,w)) : AnalyticAt ℝ (tail A) (0,w) := by
  let J := fun z : ℝ × ℝ => (z.1,z.2 + w)
  let K := fun z : ℝ × ℝ => (z.1,z.2 - w)
  have hj : AnalyticAt ℝ J 0 := (analytic_fst _).prod ((analytic_snd _).fun_add analyticAt_const)
  have hk : AnalyticAt ℝ K (0,w) :=
    (analytic_fst _).prod ((analytic_snd _).fun_sub analyticAt_const)
  have he : tail A = (tail (A ∘ J)) ∘ K := by ext; simp [tail,J,K,Function.comp_def]
  rw [he]
  exact (tail_analytic (h.comp_of_eq hj (by simp [J]))).comp_of_eq hk (by simp [K])

lemma strip_zero {g : ℝ → ℝ} (hg : AnalyticAt ℝ g w) (hw : w ∈ Icc (0:ℝ) 1)
    (h : ∀ x ∈ Icc (0:ℝ) 1, g x = 0) : ∀ᶠ x in 𝓝 w, g x = 0 := by
  apply hg.eventually_eq_zero_or_eventually_ne_zero.resolve_right
  intro he
  rcases hw.2.eq_or_lt with rfl|hlt
  · obtain ⟨x,hx,h₀,h₁⟩ := ((he.filter_mono (nhdsLT_le_nhdsNE _)).and
      (((lt_mem_nhds (zero_lt_one : (0:ℝ) < 1) : ∀ᶠ x in 𝓝 (1:ℝ), 0 < x).filter_mono
        nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
    exact hx (h _ ⟨h₀.le,le_of_lt h₁⟩)
  obtain ⟨x,hx,h₀,h₁⟩ := ((he.filter_mono (nhdsGT_le_nhdsNE _)).and
    (((gt_mem_nhds hlt : ∀ᶠ x in 𝓝 w, x < 1).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  exact hx (h _ ⟨hw.1.trans (le_of_lt h₁),h₀.le⟩)

def reduce (A : ℝ × ℝ → ℝ) (k : ℕ) := Nat.rec (motive := fun _ =>
    (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) id (fun _ next f => next (tail f)) k A

lemma reduce_succ (A : ℝ × ℝ → ℝ) (k : ℕ) : reduce A (k+1) = reduce (tail A) k := rfl

lemma reduce_an (ha : AnalyticAt ℝ A (0,w)) (k : ℕ) : AnalyticAt ℝ (reduce A k) (0,w) := by
  induction k generalizing A with
  | zero => exact ha
  | succ k ih => exact ih (tail_near ha)

lemma reduce_term (A : ℝ × ℝ → ℝ) (w : ℝ) (k : ℕ) :
    reduce A k (0,w) = term (fun s => A (s,w)) k := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih => exact ih (tail A)

end Taylor

end STLC3
