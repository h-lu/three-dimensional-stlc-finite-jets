/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FiniteTest
public import STLC3.Prohibit
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma analytic_power_lower {f : ℝ → E} (hf : AnalyticAt ℝ f 0)
    (hne : ¬∀ᶠ s in 𝓝 (0:ℝ), f s = 0) :
    ∃ k : ℕ, (fun s : ℝ => s^(k:ℝ)) =O[𝓝[>] (0:ℝ)] f := by
  obtain ⟨k,v,hv,g,hg,rfl,he⟩ := Leading.exists_of_nonzero hf hne
  have h := half_pos (norm_pos_iff.mpr hv)
  refine ⟨k,IsBigO.of_bound (‖g 0‖/2)⁻¹ ?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.norm.tendsto.eventually_const_lt
      (show ‖g 0‖/2 < ‖g 0‖ by linarith)).filter_mono nhdsWithin_le_nhds] with t ht ht'
  rw [Real.rpow_natCast,ht,norm_smul,le_inv_mul_iff₀ h,mul_comm]
  exact mul_le_mul_of_nonneg_left ht'.le (norm_nonneg _)

lemma analytic_arc_upper {γ : ℝ → E} (hγ : AnalyticAt ℝ γ 0) (hγ₀ : γ 0 = 0)
    {a : ℝ} (ha : 0 < a) (C : ℝ) :
    (fun t => C*‖γ t‖^a) =O[𝓝[>] (0:ℝ)] (fun t => t^a) := by
  obtain ⟨B,hB,hb⟩ := (Leading.of_deriv hγ hγ₀ hγ.differentiableAt.hasDerivAt).bound
  apply IsBigO.const_mul_left
  refine IsBigO.of_bound (B^a) ?_
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht'
  have ht₀ : 0 < t := ht'
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.norm_of_nonneg (Real.rpow_nonneg ht₀.le _),← Real.mul_rpow hB.le ht₀.le]
  rw [pow_one,abs_of_pos ht₀] at ht
  exact Real.rpow_le_rpow (norm_nonneg _) ht ha.le

namespace System.BadTimes

variable {m : ℕ} {X : System m} (b : BadTimes X)

lemma scale_tendsto : Tendsto b.scale atTop (𝓝[>] 0) := by
  have hh : b.scale =o[atTop] b.t := by simpa using b.scale_vs_time one_pos 1
  exact tendsto_nhdsWithin_iff.mpr ⟨hh.trans_tendsto b.limit,Eventually.of_forall b.scale_pos⟩

lemma miss_arc {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < f s) :
    (fun n => b.t n ^ n) =o[atTop] (fun n => f (b.scale n)) := by
  have hn : ¬∀ᶠ s in 𝓝 0, f s = 0 := by
    intro h
    obtain ⟨s,hs,he⟩ := (hp.and (h.filter_mono nhdsWithin_le_nhds)).exists
    exact hs.ne' he
  obtain ⟨k,hk⟩ := analytic_power_lower hf hn
  exact (b.miss_vs_scale k).trans_isBigO (hk.comp_tendsto b.scale_tendsto)

lemma arc_budget {γ : ℝ → E} (hγ : AnalyticAt ℝ γ 0) (hγ₀ : γ 0 = 0)
    {a : ℝ} (ha : 0 < a) (C : ℝ) (k : ℕ) :
    (fun n => C*‖γ (b.scale n)‖^a) =o[atTop] (fun n => b.t n ^ k) :=
  ((analytic_arc_upper hγ hγ₀ ha C).comp_tendsto b.scale_tendsto).trans_isLittleO
    (b.scale_vs_time ha k)


variable {L : State →L[ℝ] ℝ} {e : State}
    (hX : X.drift 0 = 0) (he : L e = 1)
    (h : ∀ x, L x = 0 → X.Direction x) (hv : X.Direction e)

include b hX he h hv in
/-- Local exclusion of a finite-dimensional family of strict gains.
The positive gain only has to be a lower bound on the mass. The
compensations, controls and error terms can be chosen independently
for each parameter. -/
theorem forbid_tests [FiniteDimensional ℝ E] {R : ℝ} (hR : 0 ≤ R) :
    ∃ η : ℝ, 0 < η ∧ ∀ {P : E → Prop} {f : E → ℝ}, FiniteTest P → AnalyticAt ℝ f 0 →
      ∀ {a : ℝ}, 0 < a → ∀ C : ℝ,
      (∀ᶠ z in 𝓝 0, P z → 0 < f z ∧ ∃ τ d ε, τ ≤ C*‖z‖^a ∧ d ≤ C*‖z‖^a ∧
        f z ≤ d ∧ ε ≤ η*d ∧ X.Compensated L R τ d ε) → ∀ᶠ z in 𝓝 0, ¬ P z := by
  obtain ⟨k,_,η,hη,hm⟩ := b.mass_bound hX he h hv R hR
  refine ⟨η/2,half_pos hη,?_⟩
  intro P f hP hf a ha C hn
  by_contra hfail
  obtain ⟨γ,hγ,hγ₀,hp⟩ := hP.arc hfail
  have hγt := hγ.continuousAt.tendsto
  rw [hγ₀] at hγt
  have hw := (hp.and ((hγt.eventually hn).filter_mono nhdsWithin_le_nhds)).mono
    (fun t ht => ht.2 ht.1)
  have hf' : AnalyticAt ℝ (fun t => f (γ t)) 0 :=
    (show AnalyticAt ℝ f (γ 0) by rwa [hγ₀]).comp hγ
  have hmiss := b.miss_arc hf' (hw.mono (fun _ ht => ht.1))
  have hτ := (b.arc_budget hγ hγ₀ ha C 1).def (show (0:ℝ)<1/2 by norm_num)
  have hd := (b.arc_budget hγ hγ₀ ha C k).def one_pos
  obtain ⟨n,hmb,⟨hp',τ,d,ε,hτ',hd',hfd,hε,hc⟩,ht,hd'',hg⟩ :=
    (hm.and ((b.scale_tendsto.eventually hw).and
      (hτ.and (hd.and (hmiss.def (half_pos hη)))))).exists
  rw [pow_one,Real.norm_of_nonneg (b.pos n).le] at ht
  rw [one_mul,Real.norm_of_nonneg (pow_pos (b.pos n) k).le] at hd''
  rw [Real.norm_of_nonneg (pow_pos (b.pos n) n).le,Real.norm_of_nonneg hp'.le] at hg
  have ht' : τ ≤ b.t n / 2 :=
    hτ'.trans ((le_abs_self _).trans (ht.trans_eq (by ring)))
  have hd₀ := hp'.trans_le hfd
  have hbd := hmb τ d ε ht' (hd'.trans ((le_abs_self _).trans hd'')) hc
  have hlt := mul_lt_mul_of_pos_right (half_lt_self hη) hd₀
  exact hlt.not_ge (hbd.trans (max_le hε
    (hg.trans (mul_le_mul_of_nonneg_left hfd (half_pos hη).le))))

end System.BadTimes
end STLC3
