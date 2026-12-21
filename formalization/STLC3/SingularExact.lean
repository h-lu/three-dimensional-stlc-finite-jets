/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SingularScale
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

def moment (N : ℕ) (B : ℝ × ℝ → ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  t^(N-1) * B (t,g t)

lemma Solution.formula (hw : Solution B 1 N W)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hN : C < N) (hl : Lip B δ C) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t^N * terminal W t = primitive (moment N B (terminal W)) t := by
  have hn : 0 < N := by exact_mod_cast hC.trans_lt hN
  filter_upwards [hw.solves.filter_mono nhdsWithin_le_nhds,hw.eval one_pos hδ hC hN hl]
    with t hs he
  obtain ⟨Q,hQ,hq⟩ := hs
  have hm : terminal W t = ∫ v in (0:ℝ)..1, integrand 1 N Q tip v := by
    rw [terminal,hq]; rfl
  have hi := intervalIntegral.smul_integral_comp_mul_right (a := (0:ℝ)) (b := 1)
    (moment N B (terminal W)) t
  rw [zero_mul,one_mul] at hi
  rw [hm,primitive,← hi,smul_eq_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le zero_le_one] at hv
  have hv' : v ∈ UnitTime := hv
  simp only [integrand,weight,Nat.cast_one,one_mul,tip,mul_one,extPath,
    projIcc_of_mem _ hv',hQ,he,moment,mul_pow]
  rw [mul_comm t v,show t^N = t^(N-1)*t by rw [← pow_succ,Nat.sub_add_cancel hn]]
  ring

lemma Solution.exact (hw : Solution B 1 N W) (ha : AnalyticAt ℝ B 0)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hN : C < N) (hl : Lip B δ C) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), radial (terminal W) t + (N:ℝ) * terminal W t =
      B (t,terminal W t) := by
  have hn : 0 < N := by exact_mod_cast hC.trans_lt hN
  have hg : AnalyticAt ℝ (terminal W) 0 :=
    ((ContinuousMap.evalCLM ℝ (M := ℝ) tip).analyticAt _).comp hw.analytic
  have hz : terminal W 0 = 0 := by simp [terminal,hw.zero]
  have hf : AnalyticAt ℝ (moment N B (terminal W)) 0 :=
    (analyticAt_id.fun_pow _).fun_mul
      (ha.comp_of_eq (analyticAt_id.prod hg) (Prod.ext rfl hz))
  filter_upwards [right_open (hw.formula hδ hC hN hl),self_mem_nhdsWithin,
    (hg.eventually_analyticAt.and (primitive_deriv hf)).filter_mono nhdsWithin_le_nhds]
    with t he ht hh
  have hd := (hasDerivAt_pow N t).mul hh.1.differentiableAt.hasDerivAt
  have hi := hd.unique (hh.2.congr_of_eventuallyEq he)
  change 0 < t at ht
  rw [moment,show t^N = t^(N-1)*t by rw [← pow_succ,Nat.sub_add_cancel hn]] at hi
  rw [radial,smul_eq_mul]
  apply mul_left_cancel₀ (pow_ne_zero (N-1) ht.ne')
  linarith only [hi]

theorem solve_exact (ha : AnalyticAt ℝ B 0) (hb : B 0 = 0)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hN : C < N) (hl : Lip B δ C) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), radial g s + (N:ℝ)*g s = B (s,g s) := by
  have hh : ∀ᶠ z in 𝓝 (0:ℝ), |B (0,z)| ≤ C*|z| := by
    filter_upwards [closedBall_mem_nhds 0 hδ] with z hz
    rw [mem_closedBall,Real.dist_eq,sub_zero] at hz
    simpa [← Prod.zero_eq_mk,hb] using hl 0 (left_mem_Icc.mpr hδ.le) z hz 0 (by simpa using hδ.le)
  obtain ⟨W,hW⟩ := solve ha hb (Nat.zero_lt_one) hC hN hh
  exact ⟨terminal W,((ContinuousMap.evalCLM ℝ (M := ℝ) tip).analyticAt _).comp hW.analytic,
    by simp [terminal,hW.zero],hW.exact ha hδ hC hN hl⟩

end Singular
end STLC3
