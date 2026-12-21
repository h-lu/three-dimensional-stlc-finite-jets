/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ColumnBounds
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open Times Hinge

lemma Hinge.Pairs.Coefficients.mono {n : ℕ} {α : Type*} [LinearOrder α]
    {P : Pairs α (Fin n)} {t : Times n} {C R S M : ℝ} (h : P.Coefficients t R S M)
    (hc : R ≤ C) : P.Coefficients t C S M :=
  ⟨h.big,h.pos,fun a => (h.magnitude a).trans hc,fun a =>
    (h.coeff a).trans (mul_le_mul_of_nonneg_right hc (zero_le_one.trans h.big)),h.max⟩

namespace Hierarchy.Family

variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X : System m}
    {K : ℝ}

section
variable {U : Set State} (f : Family B D F i X U K)

lemma speeds_zero :
    Tendsto (fun s => ∑ j, f.speed s j) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ha : AnalyticAt ℝ (fun s => ∑ j, f.speed s j) 0 :=
    Finset.analyticAt_fun_sum _ fun j _ => component (radial_analytic f.dur_analytic) j
  have ht := ha.continuousAt.tendsto
  simp only [speed,radial_zero,Pi.zero_apply,Finset.sum_const_zero] at ht
  exact ht.mono_left nhdsWithin_le_nhds

lemma normal_speed_zero :
    Tendsto (fun s => ‖radial f.covector s‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht := (radial_analytic f.covector_analytic).continuousAt.tendsto.norm
  rw [radial_zero,norm_zero] at ht
  exact ht.mono_left nhdsWithin_le_nhds

lemma small_speed {C : ℝ} (hc : 1 ≤ C) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), (∑ j, f.speed s j) ≤ 1/2 ∧
      2*C^2*C^2*C^2*(∑ j, f.speed s j) ≤ 1/8 ∧
      ‖radial f.covector s‖ ≤ C/2 ∧
      ‖radial f.covector s‖ * (2*C^2*C^2) ≤ 1/2 := by
  have h₁ := f.speeds_zero.const_mul (2*C^2*C^2*C^2)
  have h₂ := f.normal_speed_zero.mul_const (2*C^2*C^2)
  rw [mul_zero] at h₁
  rw [zero_mul] at h₂
  exact (f.speeds_zero.eventually_le_const (by norm_num)).and
    ((h₁.eventually_le_const (by norm_num)).and
      ((f.normal_speed_zero.eventually_le_const (by linarith)).and
        (h₂.eventually_le_const (by norm_num))))

end

variable {f : Family B D F i X {0} K} {Y : ℝ × Times n → State}

/-- The estimate is simultaneous in all ordered pairs and all admissible
coefficient choices. In particular Σ and M can be chosen after s. -/
theorem Normalized.upper (h : f.Normalized Y) (R : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ h : Ready i X (f.dur s,0),
      ∀ {α : Type} [Fintype α] [LinearOrder α] (P : Pairs α (Fin n)) (S M : ℝ),
        P.Coefficients (f.toll s) R S M →
        (∀ a, f.Live (P.i a) ∧ f.Live (P.j a)) →
        (∀ a, ∃ t : ℝ, (f.hinge s h).D (P.vector (f.hinge s h) a) =
          t • f.columnK Y s (P.i a)) →
        ∀ x : EuclideanSpace ℝ α,
          (f.hinge s h).H (P.combine (f.hinge s h) x) (P.combine (f.hinge s h) x) ≤
            (∑ a, (x a)^2 * P.diag (f.hinge s h) a) + Pairs.loss α C * M * S * ‖x‖^2 := by
  obtain ⟨U,hU,hu⟩ := f.rate_bound
  obtain ⟨V,_,hv⟩ := f.row_bounds
  obtain ⟨W,_,hw⟩ := h.bounds
  obtain ⟨_,_,ht⟩ := f.speed_bound
  let C := max (max R U) (max V W)
  have h₁ : R ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : U ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : V ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : W ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hc : 1 ≤ C := by linarith
  refine ⟨C,hc,?_⟩
  filter_upwards [f.charges,f.toll_pos,f.small_speed hc,hu,
    hv.filter_mono nhdsWithin_le_nhds,hw,ht] with s hch hp hs hr hrow hk hb
  intro h α _ _ P S M ha hl he x
  obtain ⟨ht₁,ht₂,ht₃,ht₄⟩ := hs
  have hspeed (j) := (hb j).2.2.1
  exact Pairs.upper (P := P) (A := f.hinge s h) (l := f.toll s) (dl := f.rate s)
    (W := radial f.covector s) (w := f.covector s) (k := f.columnK Y s)
    (dk := increment (atCut Y f.dur s)) (k₀ := atCut Y f.dur s 0) (live := f.Live)
    (ha.mono h₁) hc (fun j => (hp.1 j).le) hp.2
    (fun j => (hr j).2.2.1) (fun j => (hr j).2.1.trans
      (mul_le_mul_of_nonneg_right (hU.trans h₂) (hr j).2.2.1))
    (fun j => (hr j).2.2.2.trans (mul_le_mul_of_nonneg_right h₂ (hp.1 j).le))
    hspeed ht₁ ht₂ (fun j => (hrow j).trans h₃) ht₃ ht₄
    (fun j => (hk j).1.trans h₄)
    (fun j => (hk j).2.1.trans (mul_le_mul_of_nonneg_right h₄ (hspeed j)))
    (telescope (atCut Y f.dur s)) (hch h).1 (hch h).2 hl (fun j => (hk j).2.2) he x

end Hierarchy.Family
end STLC3
