/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SingularMean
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



variable {d N k : ℕ} {C t r u v : ℝ} {B : ℝ × ℝ → ℝ} {f g : ℝ → ℝ}


def argsLinear : ℝ × Track →ₗ[ℝ] C(UnitTime,ℝ × ℝ) where
  toFun p := ⟨fun x => (p.1*x.val,p.2 x),by fun_prop⟩
  map_add' p q := by
    ext x <;> simp [add_mul]
  map_smul' c p := by
    ext x <;> simp [mul_assoc]

def args : ℝ × Track →L[ℝ] C(UnitTime,ℝ × ℝ) :=
  argsLinear.mkContinuous 1 fun p => by
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    change ‖(p.1*x.val,p.2 x)‖ ≤ _
    rw [Prod.norm_def,norm_mul,Real.norm_of_nonneg x.property.1]
    exact max_le ((mul_le_of_le_one_right (norm_nonneg _) x.property.2).trans (norm_fst_le p))
      ((p.2.norm_coe_le_norm x).trans (norm_snd_le p))

lemma lift_B (ha : AnalyticAt ℝ B 0) :
    ∃ V : ℝ × Track → Track, AnalyticAt ℝ V 0 ∧
      ∀ᶠ p in 𝓝 (0 : ℝ × Track), ∀ x : UnitTime, V p x = B (p.1*x.val,p.2 x) := by
  obtain ⟨V,hV,he⟩ := Superposition.analytic UnitTime ha
  have h := args.continuous.tendsto 0
  rw [map_zero] at h
  exact ⟨V ∘ args,hV.comp_of_eq (args.analyticAt _) (map_zero _),h.eventually he⟩

def Equation (B : ℝ × ℝ → ℝ) (d N : ℕ) (t : ℝ) (W : Track) :=
  ∃ Q : Track, (∀ x : UnitTime, Q x = B (t*x.val,W x)) ∧ W = meanLinear d N Q

structure Solution (B : ℝ × ℝ → ℝ) (d N : ℕ) (W : ℝ → Track) : Prop where
  analytic : AnalyticAt ℝ W 0
  zero : W 0 = 0
  solves : ∀ᶠ t in 𝓝 (0:ℝ), Equation B d N t (W t)

theorem solve (ha : AnalyticAt ℝ B 0) (hb : B 0 = 0) (hd : 0 < d) (hC : 0 ≤ C)
    (hN : C < N) (hl : ∀ᶠ z in 𝓝 (0:ℝ), |B (0,z)| ≤ C*|z|) :
    ∃ W, Solution B d N W := by
  have hn : 0 < N := by exact_mod_cast hC.trans_lt hN
  obtain ⟨V,hV,he⟩ := lift_B ha
  let F := mean hd hn ∘ V
  have h₁ : AnalyticAt ℝ F 0 := ((mean hd hn).analyticAt _).comp hV
  have hz : V 0 = 0 := by
    ext x
    simpa [← Prod.zero_eq_mk] using (he.self_of_nhds x).trans (by
      simpa [← Prod.zero_eq_mk] using hb : B ((0:ℝ × Track).1*x.val,(0:ℝ × Track).2 x) = 0)
  have h₂ : F 0 = 0 := by simp [F,hz]
  have h₃ : ∀ᶠ p in 𝓝 (0:Track), ‖F (0,p)‖ ≤ C/N*‖p‖ := by
    obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff_ball.mp hl
    have ht := (ContinuousLinearMap.inr ℝ ℝ Track).continuous.tendsto 0
    rw [map_zero] at ht
    filter_upwards [ht.eventually he,ball_mem_nhds 0 hδ] with p hp hp'
    apply (mean_norm hd hn (V (0,p))).trans
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    have hx := p.norm_coe_le_norm x
    have hδx : p x ∈ ball 0 δ := by
      rw [mem_ball,dist_zero_right] at hp' ⊢
      exact hx.trans_lt hp'
    change ∀ x : UnitTime, V (0,p) x = B (0*x.val,p x) at hp
    rw [hp,zero_mul,Real.norm_eq_abs]
    exact (hδ' _ hδx).trans (mul_le_mul_of_nonneg_left hx hC)
  have h₄ : C/N < 1 := by rwa [div_lt_one (by positivity : 0 < (N:ℝ))]
  obtain ⟨W,hW,hW₀,hw⟩ := analytic_contraction h₁ h₂ (by positivity : 0 ≤ C/N) h₄ h₃
  refine ⟨W,hW,hW₀,?_⟩
  have ht := continuousAt_id.prodMk_nhds hW.continuousAt
  rw [hW₀] at ht
  filter_upwards [ht.eventually he,hw] with t he hw
  exact ⟨V (t,W t),he,hw⟩

end Singular
end STLC3
