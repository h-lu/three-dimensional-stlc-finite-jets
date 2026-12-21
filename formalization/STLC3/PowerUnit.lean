/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PriceLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {d : ℝ → E → ℝ}

/-- A single duration after a common change of parameter clearing
the denominators of the Puiseux exponents. -/
def PowerUnit (k : ℕ) (d : ℝ → E → ℝ) :=
  ∃ u : ℝ × E → ℝ, AnalyticAt ℝ u 0 ∧ 0 < u 0 ∧
    ∀ᶠ p in 𝓝 (0 : ℝ × E), d p.1 p.2 = p.1^k * u p

namespace PowerUnit

lemma leading (h : PowerUnit k d) :
    ∃ v, 0 < v ∧ Leading k (fun s => d s 0) v := by
  obtain ⟨u,hu,hu₀,he⟩ := h
  have ha : AnalyticAt ℝ (fun s : ℝ => (s,(0:E))) 0 := analyticAt_id.prod analyticAt_const
  exact ⟨u 0,hu₀,fun s => u (s,0),hu.comp (f := fun s : ℝ => (s,(0:E))) (x := 0) ha,rfl,ha.continuousAt.tendsto.eventually he⟩

lemma pos (h : PowerUnit k d) : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < d s 0 := by
  obtain ⟨v,hv,h₁⟩ := h.leading
  exact h₁.pos hv

lemma euler (h : PowerUnit (k+1) d) :
    Tendsto (fun s => s * deriv (fun z => d z 0) s / d s 0) (𝓝[>] (0:ℝ))
      (𝓝 ((k:ℝ)+1)) := by
  obtain ⟨v,hv,h₁⟩ := h.leading
  have hh := h₁.deriv.scaled.div h₁.scaled hv.ne'
  rw [smul_eq_mul,mul_div_cancel_right₀ _ hv.ne'] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin,h.pos] with s hs hu
  change 0 < s at hs
  simp only [Pi.div_apply,smul_eq_mul,pow_succ]
  field_simp

/-- Variation in the independent multipliers at fixed s. The
constant is uniform down to s = 0. -/
lemma row (h : PowerUnit k d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∀ w, |fderiv ℝ (d s) 0 w| ≤ C * d s 0 * ‖w‖ := by
  obtain ⟨u,hu,hu₀,he⟩ := h
  let M := ‖fderiv ℝ u 0‖ + 1
  have hm : 0 < M := by unfold M; positivity
  let C := M / (u 0 / 2)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  have h₀ : Tendsto (fun s : ℝ => (s,(0:E))) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) tendsto_id).prodMk_nhds
      tendsto_const_nhds
  have he' : ∀ᶠ s in 𝓝 (0:ℝ), ∀ᶠ y in 𝓝 (0:E), d s y = s^k*u (s,y) := by
    rw [show (0:ℝ × E) = (0,0) from rfl,nhds_prod_eq] at he
    exact he.curry
  filter_upwards [self_mem_nhdsWithin,he'.filter_mono nhdsWithin_le_nhds,
    h₀.eventually hu.eventually_analyticAt,
    (hu.fderiv.continuousAt.tendsto.comp h₀).norm.eventually_le_const
      (show ‖fderiv ℝ u 0‖ < M by unfold M; linarith),
    (hu.continuousAt.tendsto.comp h₀).eventually_const_le
      (show u 0 / 2 < u 0 by linarith)] with s hs he₁ ha hb hl
  change 0 < s at hs
  change ‖fderiv ℝ u (s,0)‖ ≤ M at hb
  change u 0 / 2 ≤ u (s,0) at hl
  have hc₁ : M ≤ C * u (s,0) := by
    calc
      _ = C * (u 0 / 2) := (div_mul_cancel₀ _ (by positivity : u 0 / 2 ≠ 0)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hc.le
  have hd := ha.differentiableAt.hasFDerivAt.comp (f := fun y : E => (s,y)) 0
    ((hasFDerivAt_const s 0).prodMk (hasFDerivAt_id _))
  have hd' := (hd.const_mul (s^k)).congr_of_eventuallyEq (f₁ := d s) he₁
  intro w
  rw [hd'.fderiv,he₁.self_of_nhds]
  change |s^k * fderiv ℝ u (s,0) (0,w)| ≤ _
  rw [abs_mul,abs_of_pos (pow_pos hs k),← Real.norm_eq_abs]
  have hh := (fderiv ℝ u (s,0)).le_opNorm (0,w)
  rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg w)] at hh
  refine (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_right (hb.trans hc₁) (norm_nonneg w))) (pow_pos hs k).le).trans_eq ?_
  ring

end PowerUnit
end STLC3
