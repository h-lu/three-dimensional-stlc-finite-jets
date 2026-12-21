/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Inverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open intervalIntegral

/-- Stop at the first threshold hit. This argument only requires continuity of the
observed scalar function. -/
theorem first_hit {f : ℝ → ℝ} {T D : ℝ} (hc : ContinuousOn f (Icc 0 T))
    (h₀ : f 0 ≤ D) (h : ∃ t ∈ Icc 0 T, D ≤ f t) :
    ∃ s ∈ Icc 0 T, f s = D ∧ ∀ w ∈ Icc 0 s, f w ≤ D := by
  let S := Icc 0 T ∩ f ⁻¹' ({D} : Set ℝ)
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have sne : S.Nonempty := by
    obtain ⟨t, ht, ht'⟩ := h
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc ht.1
      (hc.mono (Icc_subset_Icc_right ht.2)) (show D ∈ Icc (f 0) (f t) from ⟨h₀, ht'⟩)
    exact ⟨s, Icc_subset_Icc_right ht.2 hs, hs'⟩
  obtain ⟨s, ⟨hs, hs'⟩, hmin⟩ := hcompact.exists_isMinOn sne continuousOn_id
  change f s = D at hs'
  refine ⟨s, hs, hs', ?_⟩
  intro w hw
  by_contra! hw'
  have hwt := hw.2.trans hs.2
  obtain ⟨z, hz, hz'⟩ := intermediate_value_Icc hw.1
    (hc.mono (Icc_subset_Icc_right hwt)) (show D ∈ Icc (f 0) (f w) from ⟨h₀, hw'.le⟩)
  have hsz : s ≤ z := hmin (show z ∈ S from ⟨Icc_subset_Icc_right hwt hz, hz'⟩)
  have : w = s := le_antisymm hw.2 (hsz.trans hz.2)
  exact (ne_of_gt hw') (this ▸ hs')

namespace System
variable {m : ℕ} {X : System m} {T D : ℝ} {p q : ℝ → State} {u : Control m}

/-- A path driven by a measurable signal, with an arbitrary cumulative defect
bounded by D. Jumps are allowed, even at the two endpoints. -/
structure Perturbed (X : System m) (u : Control m) (p : ℝ → State) (T D : ℝ) : Prop where
  admissible : Admissible u T
  int : IntervalIntegrable (fun r => X.velocity (u r) (p r)) volume 0 T
  bound : ∀ t ∈ Icc 0 T, ‖p t - ∫ r in (0:ℝ)..t, X.velocity (u r) (p r)‖ ≤ D

/-- Delete the increments while retaining the original control. The integral of the
velocity changes by O(T D), even though individual positions can move by O(D).
No a priori bound on the path or on the number of pieces. -/
theorem Perturbed.delete (hp : X.Perturbed u p T D) (B : Region X)
    (ht : 0 ≤ T) (ht' : T < B.horizon) (hd : 0 < D) (hd' : 2 * D ≤ B.r / 2)
    (hq : X.Solves u 0 T q) :
    ∀ t ∈ Icc 0 T, ‖p t - q t‖ ≤ 2 * D ∧
      ‖(∫ r in (0:ℝ)..t, X.velocity (u r) (p r)) - q t‖ ≤ B.K * (2 * D) * t := by
  have hu := hp.admissible
  have hqr (t) (hh : t ∈ Icc 0 T) : ‖q t‖ ≤ B.r / 2 :=
    (hq.from_zero B hu (by linarith [B.short_speed ht', B.rpos]) hh).trans
      ((mul_le_mul_of_nonneg_left hh.2 B.Mpos.le).trans (B.short_speed ht').le)
  have hqb (t) (hh : t ∈ Icc 0 T) : ‖q t‖ ≤ B.r := by linarith [hqr t hh, B.rpos]
  let f := fun r => X.velocity (u r) (p r)
  let g := fun r => X.velocity (u r) (q r)
  let z := fun t => (∫ r in (0:ℝ)..t, f r) - q t
  have hf : IntervalIntegrable f volume 0 T := hp.int
  have hg : IntervalIntegrable g volume 0 T := B.integrable ht hu hq.continuousOn hqb
  have hc : ContinuousOn z (Icc 0 T) := by
    have hx := continuousOn_primitive_interval' hf left_mem_uIcc
    rw [uIcc_of_le ht] at hx
    exact hx.sub hq.continuousOn
  have hstep (s) (hs : s ∈ Icc 0 T) (hz : ‖z s‖ ≤ D) : ‖p s - q s‖ ≤ 2 * D := by
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (hp.bound s hs) hz).trans (by linarith))
  have hi (s) (hs : s ∈ Icc 0 T) (hz : ∀ w ∈ Icc 0 s, ‖z w‖ ≤ D) :
      ‖z s‖ ≤ B.K * (2 * D) * s := by
    have hiq := hq.integral B hu hqb (left_mem_Icc.mpr ht) hs
    rw [hq.initial, sub_zero] at hiq
    change q s = ∫ r in (0:ℝ)..s, g r at hiq
    unfold z
    rw [hiq, ← integral_sub (subinterval hf (left_mem_Icc.mpr ht) hs)
      (subinterval hg (left_mem_Icc.mpr ht) hs)]
    have he : |s - 0| = s := by rw [sub_zero, abs_of_nonneg hs.1]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun r => f r - g r)
      (a := (0:ℝ)) (b := s) (C := B.K * (2*D)) ?_).trans (by rw [he])
    intro w hw
    have hw' : w ∈ Icc 0 s := by simpa [uIcc_of_le hs.1] using uIoc_subset_uIcc hw
    have hwT := Icc_subset_Icc_right hs.2 hw'
    have hpq := hstep w hwT (hz w hw')
    have hpr : ‖p w‖ ≤ B.r :=
      (norm_le_norm_sub_add _ (q w)).trans (by linarith [hqr w hwT])
    exact (B.lip (hu.2 w hwT) hpr (hqb w hwT)).trans (mul_le_mul_of_nonneg_left hpq B.Kpos.le)
  have hstay : ∀ t ∈ Icc 0 T, ‖z t‖ ≤ D := by
    by_contra! hex
    obtain ⟨t, htt, htt'⟩ := hex
    obtain ⟨s, hs, hs', hz⟩ := first_hit hc.norm (by simpa [z, hq.initial] using hd.le)
      ⟨t, htt, htt'.le⟩
    have hks : B.K * s < 1/2 := by
      rw [mul_comm]
      exact (lt_div_iff₀ B.Kpos).mp (hs.2.trans_lt (ht'.trans_le (min_le_right _ _)))
    have hk := mul_lt_mul_of_pos_right hks hd
    change ‖z s‖ = D at hs'
    linarith [hi s hs hz]
  intro t htt
  exact ⟨hstep t htt (hstay t htt), hi t htt (fun w hw => hstay w (Icc_subset_Icc_right htt.2 hw))⟩


/-- Integral conditions covering Definition 4.1. The net increment is w, with height d.
Only the indicated bounds on the accumulated perturbation and final error are needed. -/
def Compensated (X : System m) (L : State →L[ℝ] ℝ) (R T d ε : ℝ) : Prop :=
  0 ≤ T ∧ 0 ≤ d ∧ 0 ≤ ε ∧ ∃ (u : Control m) (p : ℝ → State) (w : State),
    X.Perturbed u p T (R*d+ε) ∧ L w = d ∧ ‖w‖ ≤ R*d ∧
    ‖(∫ r in (0:ℝ)..T, X.velocity (u r) (p r)) + w‖ ≤ ε

variable {L : State →L[ℝ] ℝ} {R d ε : ℝ}

theorem compensated_of_increments {A E : ℝ → State}
    (hT : 0 ≤ T) (hd : 0 ≤ d) (hε : 0 ≤ ε)
    (hu : Admissible u T) (hi : IntervalIntegrable (fun t => X.velocity (u t) (p t)) volume 0 T)
    (hp : ∀ t ∈ Icc 0 T, p t = (∫ r in (0:ℝ)..t, X.velocity (u r) (p r)) + A t + E t)
    (hA : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ R*d) (hE : ∀ t ∈ Icc 0 T, ‖E t‖ ≤ ε)
    (hL : L (A T) = d) (hend : p T = 0) :
    X.Compensated L R T d ε := by
  have he := right_mem_Icc.mpr hT
  refine ⟨hT, hd, hε, u, p, A T, ⟨hu, hi, ?_⟩, hL, hA T he, ?_⟩
  · intro t ht
    rw [hp t ht, add_assoc, add_sub_cancel_left]
    exact (norm_add_le _ _).trans (add_le_add (hA t ht) (hE t ht))
  · rw [hp T he] at hend
    rw [eq_neg_of_add_eq_zero_left hend, norm_neg]
    exact hE T he

theorem Compensated.erase (hc : X.Compensated L R T d ε) (B : Region X)
    (hR : 0 ≤ R) (hd : 0 < d) (hε : ε ≤ d) (ht : T < B.horizon)
    (hd' : 2 * ((R+1)*d) ≤ B.r / 2) :
    ∃ (x w : State), x ∈ X.reachable T ∧ L w = d ∧ ‖w‖ ≤ R*d ∧
      ‖x + w‖ ≤ B.K * (2 * ((R+1)*d)) * T + ε := by
  obtain ⟨hT, _, _, u, p, w, hp, hw, hw', he⟩ := hc
  have hp' : X.Perturbed u p T ((R+1)*d) :=
    ⟨hp.admissible, hp.int, fun t ht => (hp.bound t ht).trans (by linarith)⟩
  obtain ⟨q, hq, _⟩ := B.uniform_flow hT ht hp.admissible
    (a := 0) (by rw [norm_zero]; exact (half_pos B.rpos).le)
  refine ⟨q T, w, ⟨T, hT, le_rfl, u, q, hp.admissible, hq, rfl⟩, hw, hw', ?_⟩
  have hi := (hp'.delete B hT ht (by positivity) hd' hq T (right_mem_Icc.mpr hT)).2
  rw [norm_sub_rev] at hi
  simpa only [← add_assoc, sub_add_cancel] using
    (norm_add_le _ _).trans (add_le_add hi he)

end System
end STLC3
