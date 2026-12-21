/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ChordCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z e : E} {r t δ ε η ρ κ : ℝ}

variable {ι : Type} [LinearOrder ι] {s : Set ι} {u v a b : ι}
    {Q : ι → ℝ} {Y : ι → E} {n : ℕ}

variable {T : ι → ℝ} {M N R B : ℝ}

/-- On an interval the main displacement is along a fixed ray,
with a monotone, possibly constant clock. -/
structure Drift (Y : ι → E) (Q : ι → ℝ) (s : Set ι) (e : E) (T : ι → ℝ)
    (ε η : ℝ) : Prop where
  axis : ‖e‖ ≤ 1
  bounded : ∃ N : ℝ, ∀ x ∈ s, ‖Y x‖ ≤ N
  mono : MonotoneOn T s
  large : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → (T y - T x)/2 ≤ ‖(T y - T x) • e‖
  deviation : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → ∀ M : ℝ, (∀ z ∈ Icc x y, ‖Y z‖ ≤ M) →
    ‖Y y - Y x - (T y - T x) • e‖ ≤ η/64*(M+ε*Q y+(T y-T x))

lemma Drift.span (h : Drift Y Q s e T ε η) (hs : OrdConnected s)
    (hq : MonotoneOn Q s) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b) (hQ : ε*Q b ≤ ‖Y a‖+‖Y b‖) :
    Forward e η (Y a) (Y b) := by
  let S := ‖Y a‖+‖Y b‖
  let r := T b-T a
  have hr : 0 ≤ r := sub_nonneg.mpr (h.mono ha hb hab)
  have hS : 0 ≤ S := add_nonneg (norm_nonneg _) (norm_nonneg _)
  change ε*Q b ≤ S at hQ
  let U := (fun x => ‖Y x‖) '' Icc a b
  let M := sSup U
  obtain ⟨N,hN⟩ := h.bounded
  have hI := hs.out ha hb
  have hu : BddAbove U := ⟨N,by
    rintro _ ⟨x,hx,rfl⟩
    exact hN _ (hI hx)⟩
  have hm (x) (hx : x ∈ Icc a b) : ‖Y x‖ ≤ M := le_csSup hu ⟨x,hx,rfl⟩
  have hm' : 0 ≤ M := (norm_nonneg _).trans (hm _ (left_mem_Icc.mpr hab))
  have he (x) (hx : x ∈ Icc a b) :
      ‖Y x - Y a - (T x - T a) • e‖ ≤ η/64*(M+S+r) := by
    refine (h.deviation a ha x (hI hx) hx.1 M
      (fun z hz => hm z ⟨hz.1,hz.2.trans hx.2⟩)).trans ?_
    have h₁ := (mul_le_mul_of_nonneg_left (hq (hI hx) hb hx.2) hε).trans hQ
    have h₂ : T x-T a ≤ r := sub_le_sub (h.mono (hI hx) hb hx.2) le_rfl
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hM : M ≤ S+r+η/64*(M+S+r) := by
    refine csSup_le ((nonempty_Icc.mpr hab).image _) ?_
    rintro _ ⟨x,hx,rfl⟩
    have hd := h.mono (hI hx) hb hx.2
    have ha' := h.mono ha (hI hx) hx.1
    have hw : ‖(T x-T a) • e‖ ≤ r := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ha')]
      exact (mul_le_of_le_one_right (by linarith) h.axis).trans (sub_le_sub hd le_rfl)
    have h₁ := norm_le_norm_sub_add (Y x) (Y a)
    have h₂ := norm_le_norm_sub_add (Y x-Y a) ((T x-T a) • e)
    have h₃ : ‖Y a‖ ≤ S := le_add_of_nonneg_right (norm_nonneg _)
    linarith [he x hx]
  have ht : r/2 ≤ S+η/64*(M+S+r) := by
    have h₁ := norm_le_norm_sub_add (r • e) (Y b-Y a)
    rw [norm_sub_rev (r • e)] at h₁
    have h₂ : ‖Y b-Y a‖ ≤ S := (norm_sub_le _ _).trans_eq (add_comm _ _)
    have h₃ : r/2 ≤ ‖r • e‖ := h.large a ha b hb hab
    have h₄ : ‖Y b-Y a-r • e‖ ≤ _ := he b (right_mem_Icc.mpr hab)
    linarith
  have hK := mul_le_mul_of_nonneg_right hη' (show 0 ≤ M+S+r by positivity)
  refine ⟨r,hr,by change r ≤ 4*S; linarith,?_⟩
  refine (he b (right_mem_Icc.mpr hab)).trans ?_
  change _ ≤ η*S
  linarith [mul_le_mul_of_nonneg_left (show M+S+r ≤ 64*S by linarith) hη]

end IntervalChain
end STLC3
