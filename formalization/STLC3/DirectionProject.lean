/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DirectionStep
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

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {w : ι} {W : ι → H} {P : H →L[ℝ] E}

def allowance (η ε : ℝ) := η/64 * min 1 ε

lemma allowance_pos (hη : 0 < η) (hε : 0 < ε) : 0 < allowance η ε := by
  unfold allowance
  positivity

lemma allowance_le (hη : 0 ≤ η) (hr : ρ ≤ allowance η ε) (hm : 0 ≤ M) (hb : 0 ≤ B) :
    ρ*(M+B) ≤ η/64*(M+ε*B) := by
  apply (mul_le_mul_of_nonneg_right hr (add_nonneg hm hb)).trans
  rw [allowance,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add]
  exact add_le_add (mul_le_of_le_one_left hm (min_le_left _ _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hb)

lemma Step.project (h : Step Y W P Q T s ρ)
    (h₀ : ∀ x ∈ s, 0 ≤ Q x) (hq : MonotoneOn Q s) (hs : Icc u v ⊆ s)
    (hη : 0 < η) (hr : ρ ≤ allowance η ε) (hc : Close W Q (η/64) 1 u v) :
    ∃ e T', Drift Y Q (Icc u v) e T' ε η := by
  have hb : ∃ N : ℝ, ∀ x ∈ Icc u v, ‖Y x‖ ≤ N := by
    obtain ⟨N,hN⟩ := h.bounded
    exact ⟨N,fun x hx => hN x (hs hx)⟩
  by_cases hh : ∃ a ∈ Icc u v, Visible W Q 1 a ∧ 1/2 ≤ ‖P (unit (W a))‖
  · obtain ⟨a,ha,hv,he⟩ := hh
    have hu := (h.proj _).trans_eq (unit_norm hv.1)
    refine ⟨P (unit (W a)),T,hu,hb,h.mono.mono hs,?_,?_⟩
    · intro x hx y hy he'
      have hn := sub_nonneg.mpr (h.mono (hs hx) (hs hy) he')
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hn]
      linarith [mul_le_mul_of_nonneg_left he hn]
    intro x hx y hy he' M hm
    have hM := (norm_nonneg _).trans (hm _ (left_mem_Icc.mpr he'))
    have ht := h.integral x (hs hx) y (hs hy) he' M hm (P (unit (W a))) (η/64)
      (by positivity) (fun z hz => h.approx hv ha hc (by positivity) h₀ hq hs hy
        ⟨hx.1.trans hz.1,hz.2.trans hy.2⟩ hz.2 hM)
    rw [mul_add (η/64) (_ + _)]
    exact ht.trans (add_le_add_left (allowance_le hη.le hr hM (h₀ _ (hs hy))) _)
  refine ⟨0,fun _ => 0,by simp,hb,fun _ _ _ _ _ => le_rfl,by simp,?_⟩
  intro x hx y hy he M hm
  have hM := (norm_nonneg _).trans (hm _ (left_mem_Icc.mpr he))
  have ht := h.integral x (hs hx) y (hs hy) he M hm 0 0 le_rfl
  have hn := h₀ _ (hs hy)
  simp only [smul_zero,zero_mul,zero_add,add_zero,sub_zero,sub_self] at ht ⊢
  refine (ht ?_).trans (allowance_le hη.le hr hM hn)
  intro z hz
  have h₁ : z ∈ Icc u v := ⟨hx.1.trans hz.1,hz.2.trans hy.2⟩
  by_cases hvis : Visible W Q 1 z
  · have ht : ‖P (unit (W z))‖ < 1/2 := lt_of_not_ge fun hge => hh ⟨z,h₁,hvis,hge⟩
    have hg := congrArg P (unscale (W z))
    rw [map_smul] at hg
    have hle : ‖P (W z)‖ ≤ ‖W z‖*(1/2) := by
      conv_lhs => rw [← hg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left ht.le (norm_nonneg _)
    linarith [h.cover _ (hs h₁),hm z hz]
  have hp := invisible (w := W z) hvis (by simpa using h₀ z (hs h₁))
  rw [one_mul] at hp
  linarith [h.proj (W z),hq (hs h₁) (hs hy) hz.2]

end IntervalChain
end STLC3
