/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.IndependentPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular
variable {m : ℕ} {X : System m} {i j : Label m} {x y p q : State}
  {a t r z b d u v C M D : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B H h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {A Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {T φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

variable {ε σ : ℝ} {p₁ p₂ : Space} {P : Space → ℝ}

lemma Inverse.tilt (h : Inverse Y I L) (hup : L (F.point 0 1) = (0,0,1)) (a : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ w in 𝓝 (0:Space × Space), w.1.1 = w.2.1 →
      w.2.2.2 < w.1.2.2 → |w.1.2.1-w.2.2.1| ≤ ε*(w.1.2.2-w.2.2.2) →
      0 < F.gain a (I w.2) (I w.1) := by
  obtain ⟨D,hD,hD₀,he⟩ := Average.factor h.regular
  let V := fun p : (Space × Space) × ℝ => D p.1 (0,p.2,1)
  have hv : AnalyticAt ℝ V 0 := analytic_eval (hD.comp (f := Prod.fst) (analytic_fst (0:(Space × Space) × ℝ)))
    (analyticAt_const.prod ((analytic_snd _).prod analyticAt_const))
  have h₀ : V 0 = F.point 0 1 := by
    rw [show V 0 = D 0 (0,0,1) from rfl,hD₀,h.differential.fderiv,← hup]
    exact L.symm_apply_apply _
  have ht := hv.continuousAt.tendsto
  rw [h₀] at ht
  have hp := ((tendsto_const_nhds (x := a)).mul
    (((F.P.continuous.tendsto _).comp ht).norm)).eventually_lt
    ((F.Z.continuous.tendsto _).comp ht) (by simp)
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff_ball.mp hp
  refine ⟨δ/2,half_pos hδ,?_⟩
  filter_upwards [he,ball_mem_nhds (0:Space × Space) hδ] with w hw hh' hx hz hy
  let d := w.1.2.2-w.2.2.2
  let r := (w.1.2.1-w.2.2.1)/d
  have hd : 0 < d := sub_pos.mpr hz
  have hr : |r| ≤ δ/2 := by
    rw [show r = _ / d from rfl,abs_div,abs_of_pos hd,div_le_iff₀ hd]
    exact hy
  have hb : (w,r) ∈ ball (0:(Space × Space) × ℝ) δ := by
    rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,Real.norm_eq_abs]
    rw [mem_ball,dist_zero_right] at hh'
    exact ⟨hh',hr.trans_lt (half_lt_self hδ)⟩
  refine displacement (p := V (w,r)) ?_ hd (hh _ hb)
  have hs : w.1-w.2 = d • ((0,r,1):Space) := by
    ext <;> simp [hx,r,mul_div_cancel₀ _ hd.ne']
    rfl
  rw [hw,hs,map_smul]

lemma small_variation (h : AnalyticAt ℝ P 0) (hz : fderiv ℝ P 0 = 0) (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 (0:Space × Space), |P w.1-P w.2| ≤ ε*‖w.1-w.2‖ := by
  obtain ⟨D,hD,hD₀,he⟩ := Average.factor h
  rw [hz] at hD₀
  have hv := hD.continuousAt.norm.eventually_le_const (by simpa [hD₀] using hε : ‖D 0‖ < ε)
  filter_upwards [he,hv] with w hw hh
  rw [hw,← Real.norm_eq_abs]
  exact ((D w).le_opNorm _).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))

lemma tilt_small {x y : ℝ} (h₁ : σ < 1) (h₂ : C*σ < 1)
    (hc : 0 ≤ C) (h : x ≤ σ*max x |y|) (hh : -y < C*x) :
    0 < y ∧ x ≤ σ*y := by
  have he : x ≤ |y| := by
    by_contra! he
    rw [max_eq_left he.le] at h
    exact (mul_lt_of_lt_one_left (lt_of_le_of_lt (abs_nonneg _) he) h₁).not_ge h
  rw [max_eq_right he] at h
  have hy : 0 < y := by
    by_contra! hy
    rw [abs_of_nonpos hy] at h
    have hl := mul_le_mul_of_nonneg_left h hc
    rw [← mul_assoc] at hl
    exact (hh.trans_le hl).not_ge (mul_le_of_le_one_left (neg_nonneg.mpr hy) h₂.le)
  rw [abs_of_pos hy] at h
  exact ⟨hy,h⟩

lemma Inverse.align (h : Inverse Y I L) (hup : L (F.point 0 1) = (0,0,1))
    (hp : AnalyticAt ℝ P 0) (hz : fderiv ℝ P 0 = 0) (a : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ w in 𝓝 (0:Space × Space), w.1.1 = w.2.1 →
      |w.1.2.1-w.2.2.1| ≤ |P w.1 - P w.2| →
      w.2.2.2 < w.1.2.2 + C*|w.1.2.1-w.2.2.1| →
      0 < F.gain a (I w.2) (I w.1) := by
  obtain ⟨ε,hε,he⟩ := h.tilt hup a
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (show 0 < min ε (1/(C+1)) from by positivity)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hδ'
  have h₃ := (lt_div_iff₀ (by positivity : 0 < C+1)).mp h₂
  filter_upwards [he,small_variation hp hz hδ] with w hh hv hx ht hs
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,hx,sub_self,
    abs_zero,max_eq_right (show 0 ≤ max |w.1.2.1 - w.2.2.1| |w.1.2.2 - w.2.2.2|
      from (abs_nonneg _).trans (le_max_left _ _))] at hv
  obtain ⟨hy,hr⟩ := tilt_small (by nlinarith) (by linarith) hC (ht.trans hv)
    (by linarith)
  exact hh hx (sub_pos.mp hy) (hr.trans (mul_le_mul_of_nonneg_right h₁.le hy.le))

end MonotoneChart
end STLC3
