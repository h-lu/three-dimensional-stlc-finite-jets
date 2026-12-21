/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SingularShadow
public import STLC3.Primitive
public import STLC3.Radial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Singular
open Average
variable {d N k : ℕ} {C t r u v δ : ℝ} {B : ℝ × ℝ → ℝ} {f g : ℝ → ℝ}
    {W : ℝ → Track} {p q : Track}

lemma Equation.unique (hd : 0 < d) (hC : 0 ≤ C) (hN : C < N)
    (hl : Lip B δ C) (ht : t ∈ Icc 0 δ)
    (hp : Equation B d N t p) (hp' : ‖p‖ ≤ δ)
    (hq : Equation B d N t q) (hq' : ‖q‖ ≤ δ) : p = q := by
  obtain ⟨P,hP,he⟩ := hp
  obtain ⟨Q,hQ,hf⟩ := hq
  have hn : 0 < N := by exact_mod_cast hC.trans_lt hN
  have hh : ‖P-Q‖ ≤ C*‖p-q‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    rw [ContinuousMap.sub_apply,hP,hQ,Real.norm_eq_abs]
    have h₁ : t*x.val ∈ Icc 0 δ :=
      ⟨mul_nonneg ht.1 x.property.1,(mul_le_of_le_one_right ht.1 x.property.2).trans ht.2⟩
    have h₂ : |p x| ≤ δ := (p.norm_coe_le_norm x).trans hp'
    have h₃ : |q x| ≤ δ := (q.norm_coe_le_norm x).trans hq'
    exact (hl _ h₁ _ h₂ _ h₃).trans (mul_le_mul_of_nonneg_left
      ((p-q).norm_coe_le_norm x) hC)
  have hu : ‖p-q‖ ≤ ‖P-Q‖ / N := by rw [he,hf,← map_sub]; exact mean_norm hd hn _
  rw [le_div_iff₀ (by positivity : 0 < (N:ℝ))] at hu
  by_contra h
  exact (mul_lt_mul_of_pos_right hN (norm_sub_pos_iff.mpr h)).not_ge
    (by linarith only [hh,hu])

def rescale (x : UnitTime) (p : Track) : Track :=
  ⟨fun y => p ⟨y.val*x.val,mul_nonneg y.property.1 x.property.1,
    (mul_le_of_le_one_right y.property.1 x.property.2).trans y.property.2⟩,by fun_prop⟩

lemma rescale_le (x : UnitTime) (p : Track) : ‖rescale x p‖ ≤ ‖p‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => p.norm_coe_le_norm _

lemma Equation.rescale (h : Equation B d N t p) (x : UnitTime) :
    Equation B d N (t*x.val) (Singular.rescale x p) := by
  obtain ⟨Q,hQ,hp⟩ := h
  refine ⟨Singular.rescale x Q,?_,?_⟩
  · intro y
    simp only [Singular.rescale,ContinuousMap.coe_mk,hQ,mul_right_comm t x.val,mul_assoc]
  rw [hp]
  ext y
  change (∫ v in (0:ℝ)..1, weight d N v * extPath Q (v*(y.val*x.val))) =
    ∫ v in (0:ℝ)..1, integrand d N (Singular.rescale x Q) y v
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le zero_le_one] at hv
  have hm : v*y.val ∈ UnitTime :=
    ⟨mul_nonneg hv.1 y.property.1,(mul_le_of_le_one_right hv.1 y.property.2).trans hv.2⟩
  have hm' : v*y.val*x.val ∈ UnitTime :=
    ⟨mul_nonneg hm.1 x.property.1,(mul_le_of_le_one_right hm.1 x.property.2).trans hm.2⟩
  dsimp only
  rw [← mul_assoc,integrand,extPath,extPath,projIcc_of_mem _ hm,projIcc_of_mem _ hm']
  rfl

def tip : UnitTime := ⟨1,right_mem_Icc.mpr zero_le_one⟩
def terminal (W : ℝ → Track) (t : ℝ) := W t tip

lemma Solution.eval (hw : Solution B d N W) (hd : 0 < d) (hδ : 0 < δ)
    (hC : 0 ≤ C) (hN : C < N) (hl : Lip B δ C) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x : UnitTime, W t x = terminal W (t*x.val) := by
  have ht := hw.analytic.continuousAt.tendsto.norm
  rw [hw.zero,norm_zero] at ht
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), Equation B d N t (W t) ∧ ‖W t‖ ≤ δ ∧ t ≤ δ :=
    hw.solves.and ((ht.eventually_le_const hδ).and (ge_mem_nhds hδ))
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp hp
  filter_upwards [Ioo_mem_nhdsGT hr] with t h x
  have hs := hh (show t ∈ ball (0:ℝ) r from by
    simpa [mem_ball,Real.dist_eq,abs_of_pos h.1] using h.2)
  have h₁ := mul_nonneg h.1.le x.property.1
  have h₂ := (mul_le_of_le_one_right h.1.le x.property.2).trans_lt h.2
  have hu := hh (show t*x.val ∈ ball (0:ℝ) r from by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg h₁]; exact h₂)
  have he := (hs.1.rescale x).unique hd hC hN hl ⟨h₁,hu.2.2⟩
    ((rescale_le _ _).trans hs.2.1) hu.1 hu.2.1
  rw [terminal,← he]
  simp [rescale,tip]

end Singular
end STLC3
