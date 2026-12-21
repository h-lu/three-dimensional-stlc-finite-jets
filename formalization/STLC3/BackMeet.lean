/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BackStop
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

structure BarrierData (A H B : ℝ → ℝ) (t : ℝ) : Prop where
  left : ContinuousOn (Singular.height A) (Icc 0 t)
  right : ContinuousOn (Singular.height B) (Icc 0 t)
  level : ContinuousOn (Singular.height H) (Icc 0 t)
  left' : ∀ u ∈ Ioc 0 t, HasDerivAt (Singular.height A) (speed A u) u
  level' : ∀ u ∈ Ioc 0 t, HasDerivAt (Singular.height H) (speed H u) u

lemma Outer.data (ha : Outer k C A H) (hb : FiniteGerm B) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), BarrierData A H B t := by
  filter_upwards [height_cont ha.germ,height_cont hb,height_cont ha.finite,
    Motion.short_ioc ha.germ.velocity,Motion.short_ioc ha.finite.velocity]
    with t hl hr hz hl' hz' using ⟨hl,hr,hz,hl',hz'⟩

structure Meeting (B H : ℝ → ℝ) (t : ℝ) (w : Space) : Prop where
  above : Singular.height H w.2.1 < w.2.2
  stop : w.2.1 = 0 ∨ w.2.1 ∈ Ioc 0 t ∧ w.1 = B w.2.1

lemma back_meet (ht : 0 < t) (hr : 0 < r) (hd : 0 < d) (hl : t ≤ d*r)
    (h₀ : γ 0 = (A t,t,Singular.height H t)) (hb : A t < B t)
    (G : BarrierData A H B t)
    (he : ∀ s ∈ Icc 0 r, D.BackStep v γ s ∧ d ≤ D.across v (γ s))
    (hc : ∀ s ∈ Icc 0 r, (γ s).2.1 ∈ Ioc 0 t → (γ s).1 = A (γ s).2.1 →
      (γ s).2.1 * D.longitudinal v (γ s) < radial A (γ s).2.1 * D.across v (γ s))
    (hz : ∀ s ∈ Icc 0 r, 0 < (γ s).2.1 →
      (γ s).1 ∈ uIcc (A (γ s).2.1) (B (γ s).2.1) →
        -K*|deficit H (γ s)| < D.defect v H (γ s)) :
    ∃ s ∈ Ioc 0 r, Meeting B H t (γ s) := by
  obtain ⟨u,hu,h₁,hy,hp⟩ := backward_zero (y := fun s => (γ s).2.1) hr ht
    (by rw [h₀]) hd hl (fun s hs => ⟨_,(he s hs).2,(he s hs).1.snd.fst⟩)
  have hi : Icc 0 u ⊆ Icc 0 r := Icc_subset_Icc_right hu.2
  have hx := guard_x h₀ (fun s hs => (he s (hi hs)).1) hy hp G.left G.left'
    (fun s hs => hc s (hi (Ico_subset_Icc_self hs))
      ⟨hp s hs,(hy s (Ico_subset_Icc_self hs)).2⟩)
  have hγ : ContinuousOn γ (Icc 0 u) :=
    fun s h => (he s (hi h)).1.continuousAt.continuousWithinAt
  have hi₀ : (γ 0).2.1*(γ 0).1 < Singular.height B (γ 0).2.1 := by
    rw [h₀]
    exact mul_lt_mul_of_pos_left hb ht
  obtain ⟨s,hs,hs',hw⟩ := early_meet hu.1 (hγ.snd.fst.mul hγ.fst)
    (G.right.comp hγ.snd.fst hy) hi₀
  have hi' : Icc 0 s ⊆ Icc 0 u := Icc_subset_Icc_right hs.2
  have hm (a) (ha : a ∈ Ico 0 s) : a ∈ Ico 0 u := ⟨ha.1,ha.2.trans_le hs.2⟩
  refine ⟨s,⟨hs.1,hs.2.trans hu.2⟩,?_,?_⟩
  · rw [← sub_pos,← neg_sub]
    refine strict_terminal (x := fun r => -deficit H (γ r)) (C := K) hs.1
      (((G.level.comp hγ.snd.fst hy).sub hγ.snd.snd).neg.mono hi')
      (by simp [deficit,h₀]) ?_
    intro a ha
    have hi₁ := hi' (Ico_subset_Icc_self ha)
    have hi₂ := hi hi₁
    have ha' := hm a ha
    have hy' := hp a ha'
    have hₓ : (γ a).1 ≤ B (γ a).2.1 :=
      le_of_mul_le_mul_left (hw a (Ico_subset_Icc_self ha)) hy'
    have hdef := hz a hi₂ hy' (Icc_subset_uIcc ⟨hx a ha',hₓ⟩)
    exact ⟨_,by rw [abs_neg]; exact hdef,(he a hi₂).1.height (G.level' _ ⟨hy',(hy a hi₁).2⟩)⟩
  · rcases hs.2.eq_or_lt with h|h
    · exact .inl ((congrArg (fun s => (γ s).2.1) h).trans h₁)
    have hp' := hp s ⟨hs.1.le,h⟩
    exact .inr ⟨⟨hp',(hy s (Ioc_subset_Icc_self hs)).2⟩,
      mul_left_cancel₀ hp'.ne' (hs'.resolve_left h.ne)⟩

end Channel
end MonotoneChart
end STLC3
