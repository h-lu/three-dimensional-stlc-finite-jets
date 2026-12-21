/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TerminalBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular Division
namespace Channel
variable {m : ℕ} {F : Frame} {X : System m} {i : Label m} (D : Channel F X i)
  {v : Input m} (hv : InCube v) {u : Input m} {t s r x z a b c e C L M : ℝ}
  {k n : ℕ} {p : Pair} {w : Space} {Q P : ℝ → State} {A B H T U Z : ℝ → ℝ}

variable {D hv} {δ : ℝ} {S : Space → ℝ}
open Position

open Traverse
variable {γ : ℝ → Space} {K d : ℝ}

/-- Under the backward flow the two horizontal coordinates decrease
at rates given by the corresponding components of the slow field. -/
def BackStep (D : Channel F X i) (v : Input m) (γ : ℝ → Space) (s : ℝ) :=
  HasDerivAt γ (-D.longitudinal v (γ s),-D.across v (γ s),-D.climb v (γ s)) s

def driftGap (A : ℝ → ℝ) (γ : ℝ → Space) (s : ℝ) :=
  (γ s).2.1*(γ s).1-Singular.height A (γ s).2.1

lemma height_cont (ha : FiniteGerm A) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ContinuousOn (Singular.height A) (Icc 0 t) := by
  filter_upwards [Motion.short_ioc ha.velocity] with t ht u hu
  rcases hu.1.eq_or_lt with he|he
  · subst u
    have h₀ : ContinuousWithinAt (Singular.height A) (Ioi 0) 0 := by
      rw [ContinuousWithinAt,height_zero]
      exact ha.height_limit
    exact (continuousWithinAt_Ioi_iff_Ici.mp h₀).mono Icc_subset_Ici_self
  exact (ht u ⟨he,hu.2⟩).continuousAt.continuousWithinAt

lemma BackStep.gap (h : D.BackStep v γ s) (hx : (γ s).1 = A (γ s).2.1)
    (ha : HasDerivAt (Singular.height A) (speed A (γ s).2.1) (γ s).2.1) :
    HasDerivAt (driftGap A γ)
      (radial A (γ s).2.1*D.across v (γ s)-(γ s).2.1*D.longitudinal v (γ s)) s := by
  unfold BackStep at h
  have hy : HasDerivAt (fun r => (γ r).2.1) (-D.across v (γ s)) s := h.snd.fst
  have hx' : HasDerivAt (fun r => (γ r).1) (-D.longitudinal v (γ s)) s := h.fst
  have he := (hy.fun_mul hx').sub (ha.comp s hy)
  convert he using 1 <;> try rfl
  simp only [speed,hx]
  ring

lemma BackStep.height (h : D.BackStep v γ s)
    (ha : HasDerivAt (Singular.height H) (speed H (γ s).2.1) (γ s).2.1) :
    HasDerivAt (fun r => -deficit H (γ r)) (D.defect v H (γ s)) s := by
  unfold BackStep at h
  have he := ((ha.comp s h.snd.fst).sub h.snd.snd).neg
  convert he using 1 <;> try rfl
  simp only [defect]
  ring

lemma guard_x (h₀ : γ 0 = (A t,t,Singular.height H t))
    (hd : ∀ s ∈ Icc 0 r, D.BackStep v γ s)
    (hy : ∀ s ∈ Icc 0 r, (γ s).2.1 ∈ Icc 0 t)
    (hp : ∀ s ∈ Ico 0 r, 0 < (γ s).2.1)
    (ha : ContinuousOn (Singular.height A) (Icc 0 t))
    (hv : ∀ u ∈ Ioc 0 t, HasDerivAt (Singular.height A) (speed A u) u)
    (hc : ∀ s ∈ Ico 0 r, (γ s).1 = A (γ s).2.1 →
      (γ s).2.1 * D.longitudinal v (γ s) < radial A (γ s).2.1 * D.across v (γ s)) :
    ∀ s ∈ Ico 0 r, A (γ s).2.1 ≤ (γ s).1 := by
  have hγ : ContinuousOn γ (Icc 0 r) := fun s h => (hd s h).continuousAt.continuousWithinAt
  have hh : ContinuousOn (driftGap A γ) (Icc 0 r) :=
    (hγ.snd.fst.mul hγ.fst).sub (ha.comp hγ.snd.fst hy)
  have he : ∀ s ∈ Icc 0 r, 0 ≤ driftGap A γ s := by
    refine barrier hh (by simp [driftGap,h₀,Singular.height]) ?_
    intro s hs hg
    have hl := hp s hs
    have hi := Ico_subset_Icc_self hs
    have hx := mul_left_cancel₀ hl.ne' (sub_eq_zero.mp hg)
    exact ⟨_,sub_pos.mpr (hc s hs hx),(hd s hi).gap hx (hv _ ⟨hl,(hy s hi).2⟩)⟩
  exact fun s hs => le_of_mul_le_mul_left (sub_nonneg.mp (he s (Ico_subset_Icc_self hs))) (hp s hs)

end Channel
end MonotoneChart
end STLC3
