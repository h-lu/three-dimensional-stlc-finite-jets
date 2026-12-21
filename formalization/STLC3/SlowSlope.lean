/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowSupply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular Division
namespace Channel
variable {m : ℕ} {F : Frame} {X : System m} {i : Label m} (D : Channel F X i)
  {v : Input m} (hv : InCube v) {u : Input m} {t s r x z a b c e C L M : ℝ}
  {k n : ℕ} {p : Pair} {w : Space} {Q P : ℝ → State} {A B H T U Z : ℝ → ℝ}

open Twin.Scale
variable {D}
namespace Outward
variable (O : D.Outward v k c e)
include O

lemma across_lead : Leading k (D.across v ∘ line) c :=
  O.leading.clm (A := fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ) analyticAt_const

lemma climb_lead : Leading k (D.climb v ∘ line) e :=
  O.leading.clm (A := fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ) analyticAt_const

lemma unit_slope :
    ∃ S : Space → ℝ, Func S ∧ AnalyticAt ℝ S 0 ∧ S 0 = e/c ∧
      ∀ᶠ p in 𝓝 (0:Space), 0 < p.1 →
        c/2*p.1^k ≤ D.across v (pack k p) ∧
        D.climb v (pack k p) = S p * D.across v (pack k p) := by
  obtain ⟨f,hf,hf₀,he⟩ := order (D.across_an v) O.across_lead
  obtain ⟨g,hg,hg₀,hh⟩ := order (D.climb_an v) O.climb_lead
  have ha := hg.fun_div hf (hf₀.trans_ne O.rise.ne')
  obtain ⟨S,hS,hg'⟩ := analytic_germ ha
  refine ⟨S,hS,ha.congr hg',hg'.self_of_nhds.symm.trans (by dsimp only; rw [hf₀,hg₀]),?_⟩
  have hc := O.rise
  filter_upwards [he,hh,hg',hf.continuousAt.eventually_const_lt
    (by rw [hf₀]; linarith : c/2 < f 0)] with p he hh hg hp hx
  rw [he,hh,← hg,mul_left_comm,div_mul_cancel₀ _ ((half_pos hc).trans hp).ne']
  exact ⟨by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hp.le (by positivity),rfl⟩

end Outward

def scale_in (p : Space) := (p.1,p.2.1,p.2.1*p.2.2)
def lifted (S : Space → ℝ) := S ∘ scale_in

lemma scale_in_zero (z : ℝ) : scale_in (0,0,z) = 0 := by
  simp [scale_in,Prod.zero_eq_mk]

lemma scale_in_an (w : Space) : AnalyticAt ℝ scale_in w :=
  (analytic_fst _).prod (((analytic_fst _).comp (analytic_snd _)).prod
    (((analytic_fst _).comp (analytic_snd _)).fun_mul ((analytic_snd _).comp (analytic_snd _))))

lemma lifted_tube {S : Space → ℝ} (ha : AnalyticAt ℝ S 0) (hm : |S 0| < M)
    {P : Space → Prop} (hp : ∀ᶠ p in 𝓝 (0:Space), P p) (C : ℝ) :
    ∀ᶠ p in 𝓝 (0:Pair), ∀ z ∈ Icc (-C) C,
      P (scale_in (p.1,p.2,z)) ∧ AnalyticAt ℝ (lifted S) (p.1,p.2,z) ∧
      |lifted S (p.1,p.2,z)| ≤ M ∧ ‖MonotoneChart.vertical (lifted S) (p.1,p.2,z)‖ ≤ 1/10 := by
  apply tube (P := fun a : Pair × ℝ => P (scale_in (a.1.1,a.1.2,a.2)) ∧
      AnalyticAt ℝ (lifted S) (a.1.1,a.1.2,a.2) ∧
      |lifted S (a.1.1,a.1.2,a.2)| ≤ M ∧
      ‖MonotoneChart.vertical (lifted S) (a.1.1,a.1.2,a.2)‖ ≤ 1/10) isCompact_Icc
  intro z _
  have ht : Tendsto (fun p : Pair × ℝ => (p.1.1,p.1.2,p.2)) (𝓝 (0,z)) (𝓝 (0,0,z)) :=
    (show ContinuousAt (fun p : Pair × ℝ => (p.1.1,p.1.2,p.2)) (0,z) by fun_prop).tendsto
  have hs := (scale_in_an (0,0,z)).continuousAt.tendsto
  rw [scale_in_zero] at hs
  have hl : AnalyticAt ℝ (lifted S) (0,0,z) :=
    ha.comp_of_eq (scale_in_an _) (scale_in_zero z)
  have hv : AnalyticAt ℝ (MonotoneChart.vertical (lifted S)) (0,0,z) :=
    analytic_eval hl.fderiv analyticAt_const
  have h₀ : MonotoneChart.vertical (lifted S) (0,0,z) = 0 :=
    (vertical_deriv hl).unique ((hasDerivAt_const z (S 0)).congr_of_eventuallyEq
      (Eventually.of_forall fun u => congrArg S (scale_in_zero u)))
  have hx : |lifted S (0,0,z)| < M := by rwa [lifted,Function.comp_apply,scale_in_zero]
  apply ht.eventually (p := fun w => P (scale_in w) ∧ AnalyticAt ℝ (lifted S) w ∧
    |lifted S w| ≤ M ∧ ‖MonotoneChart.vertical (lifted S) w‖ ≤ 1/10)
  filter_upwards [hs.eventually hp,hl.eventually_analyticAt,
    hl.continuousAt.abs.eventually_le_const hx,hv.continuousAt.norm.eventually_le_const
      (by rw [h₀,norm_zero]; norm_num : ‖MonotoneChart.vertical (lifted S) (0,0,z)‖ < 1/10)]
    with w hp ha hb hc
  exact ⟨hp,ha,hb,hc⟩

end Channel
end MonotoneChart
end STLC3
