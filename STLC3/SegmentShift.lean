/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NoRawTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

variable {α C : ℝ} {P : State → ℝ → Prop} {u' v' : ℝ → ℝ} {p' q' : ℝ → State}

variable {β A B' u v ρ w' : ℝ}

variable {rev : Bool} {G : ℝ → ℝ} {N : ℕ} {j' : ℕ} {r' : ℝ → State}

variable {z' : ℕ → ℝ → State} {w : State} {H : ℕ → ℝ}

variable {west : Bool} {s' t' : ℝ}

variable {p₀ q₀ : ℝ → ℝ → State} {τ ξ r₀ s₀ : ℝ → ℝ} {d' : ℕ}

variable {D M : ℕ} {σ ω R G' : ℝ → ℝ}


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Pack E}
    {p₁ q₁ z₁ : State} {w₁ w₂ : ℝ}


variable {A' : Study} {U V' : Move} {d₁ : ℕ}

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {B' : Pack H}
    {Z : Axis} {μ δ' : ℝ} {z₀ : ℕ → State}

open Study
variable {Z₀ : ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}

variable {e₀ : ℕ}

lemma shift_mem (hd : s - d = r) (hx : x ∈ Icc s (s+1)) :
    x-d ∈ Icc r (r+1) := ⟨by linarith only [hd,hx.1],by linarith only [hd,hx.2]⟩

lemma shift_mem' (hd : s - d = r) (hy : y ∈ Icc x (s+1)) :
    y-d ∈ Icc (x-d) (r+1) := ⟨by linarith only [hy.1],by linarith only [hd,hy.2]⟩

lemma SegmentType.shift (h : SegmentType X L Z μ p₀ τ r) (hd : s-d = r)
    (he : ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ t ∈ Icc s (s+1), q₀ y t = p₀ y (t-d))
    (ht : ∀ᶠ y in 𝓝[>] (0:ℝ), τ y ≤ σ y) : SegmentType X L Z μ q₀ σ s := by
  rcases h with h|⟨i,hi,h⟩|h
  · left
    filter_upwards [h,he,ht] with y h he ht u hu v hv
    rw [he _ hu,he _ hv]
    exact (h _ (shift_mem hd hu) _ (shift_mem hd hv)).trans
      (add_le_add (mul_le_mul_of_nonneg_right ht (norm_nonneg _)) le_rfl)
  · refine .inr (.inl ⟨i,hi,?_⟩)
    filter_upwards [h,he,ht] with y h he ht u hu v hv
    obtain ⟨b,hb,hh,hw⟩ := h _ (shift_mem hd hu) _ (shift_mem' hd hv)
    rw [he _ hu,he _ ⟨hu.1.trans hv.1,hv.2⟩]
    refine ⟨b,Icc_subset_Icc_right ht hb,hh,?_⟩
    intro w hw'
    obtain ⟨x,hx,hx'⟩ := hw _ hw'
    have hm : x+d ∈ Icc u v := ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    exact ⟨_,hm,by rw [he _ (Icc_subset_Icc hu.1 hv.2 hm),add_sub_cancel_right,hx']⟩
  refine .inr (.inr ?_)
  filter_upwards [h,he] with y h he u hu v hv
  rw [he _ hu,he _ ⟨hu.1.trans hv.1,hv.2⟩]
  exact h _ (shift_mem hd hu) _ (shift_mem' hd hv)

lemma SegmentType.enlarge (h : SegmentType X L Z μ p₀ τ r)
    (ht : ∀ᶠ y in 𝓝[>] (0:ℝ), τ y ≤ σ y) : SegmentType X L Z μ p₀ σ r :=
  h.shift (sub_zero r) (Eventually.of_forall fun _ _ _ => by rw [sub_zero]) ht

lemma splice_right (h : p' s = q' 0) (ht : s ≤ t) :
    splice s p' q' t = q' (t-s) := by
  rcases ht.eq_or_lt with h'|h'
  · subst t
    simp [splice,h]
  exact ite_eq_right h'.not_ge

lemma splice_cont (hp : ContinuousOn p' (Icc 0 s)) (hq : ContinuousOn q' (Icc 0 t))
    (h : p' s = q' 0) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ContinuousOn (splice s p' q') (Icc 0 (s+t)) := by
  rw [← Icc_union_Icc_eq_Icc hs (le_add_of_nonneg_right ht)]
  apply ContinuousOn.union_of_isClosed _ _ isClosed_Icc isClosed_Icc
  · exact hp.congr fun _ e => ite_eq_left e.2
  have he : ContinuousOn (fun x => q' (x-s)) (Icc s (s+t)) := by
    apply hq.comp (show ContinuousOn (fun x => x-s) _ from
      (continuous_id.sub continuous_const).continuousOn)
    exact fun _ hx => ⟨sub_nonneg.mpr hx.1,by dsimp only; linarith only [hx.2]⟩
  exact he.congr fun _ e => splice_right h e.1

def concatenate (N : ℕ) (p q : ℝ → ℝ → State) (r : ℝ) := splice N (p r) (q r)

lemma Confined.concatenate (hp : Confined N p₀) (hq : Confined M q₀) :
    Confined (N+M) (Cut.concatenate N p₀ q₀) := by
  intro δ hδ
  filter_upwards [hp δ hδ,hq δ hδ] with r hp hq x hx
  rw [Nat.cast_add] at hx
  unfold Cut.concatenate splice
  split
  · exact hp _ ⟨hx.1,by assumption⟩
  next h => exact hq _ ⟨sub_nonneg.mpr (le_of_not_ge h),by linarith only [hx.2]⟩

end Cut
end System
end STLC3
