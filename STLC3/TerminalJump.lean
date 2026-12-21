/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ArcBounds
public import STLC3.Orientation
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {m : ℕ} {X : System m}

lemma linear_at_zero [CompleteSpace H] {f : E → H} (hf : AnalyticAt ℝ f 0) (hf₀ : f 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 0, ‖f x‖ ≤ C*‖x‖ := by
  obtain ⟨K,S,hS,hK⟩ := hf.contDiffAt.exists_lipschitzOnWith
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [hS] with x hx
  have he := hK.dist_le_mul _ hx _ (mem_of_mem_nhds hS)
  rw [hf₀,dist_zero_right,dist_zero_right] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _))

theorem System.terminal_jump {T R : ℝ} {q : State} {L : State →L[ℝ] ℝ}
    (ht : T < X.region.horizon) (hq : q ∈ X.reachable T) (hd : 0 ≤ -L q)
    (hR : ‖q‖ ≤ R * (-L q)) :
    ∃ τ ≤ T, X.Compensated L R τ (-L q) 0 := by
  obtain ⟨τ,hτ,hτ',u,p,hu,hp,rfl⟩ := hq
  let B := X.region
  have hb : ∀ t ∈ Icc 0 τ, ‖p t‖ ≤ B.r := fun t h =>
    (hp.stays B hu (by rw [norm_zero,zero_add]; exact
      (B.short_speed (hτ'.trans_lt ht)).trans (half_lt_self B.rpos)) t h).le
  have hint (s) (hs : s ∈ Icc 0 τ) :
      (∫ r in (0:ℝ)..s, X.velocity (u r) (p r)) = p s := by
    rw [← hp.integral B hu hb (left_mem_Icc.mpr hτ) hs,hp.initial,sub_zero]
  refine ⟨τ,hτ',hτ,hd,le_rfl,u,p,-p τ,
    ⟨hu,B.integrable hτ hu hp.continuousOn hb,?_⟩,map_neg _ _,by rwa [norm_neg],?_⟩
  · intro t ht'
    rw [hint _ ht',sub_self,norm_zero,add_zero]
    exact (norm_nonneg _).trans hR
  · rw [hint _ (right_mem_Icc.mpr hτ),add_neg_cancel,norm_zero]

lemma Word.finite_positive {w : Word m E} (hw : w.Based 0) :
    FiniteTest (fun x => w.Positive x) := by
  induction w with
  | nil => simpa [Positive] using FiniteTest.const (E := E) True
  | cons i w ih =>
    obtain ⟨hi,hw⟩ := based_cons.mp hw
    simpa only [positive_cons] using (FiniteTest.le
      (analyticAt_const (v := 0)) hi.1).and (ih hw)

namespace Frame.Oriented
variable [FiniteDimensional ℝ E] {F : Frame} (h : F.Oriented X)
    (hX : X.drift 0 = 0) (hf : ¬X.PowerBall)
include h hX hf

/-- The negative height of an actual analytic family cannot carry a
fixed fraction of its displacement. -/
theorem terminal {P : E → Prop} {q : E → State} {t : E → ℝ}
    (hP : FiniteTest P) (hq : AnalyticAt ℝ q 0) (hq₀ : q 0 = 0)
    (ht : AnalyticAt ℝ t 0) (ht₀ : t 0 = 0)
    (hr : ∀ᶠ z in 𝓝 0, P z → q z ∈ X.reachable (t z)) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ z in 𝓝 0, P z → 0 < -F.Z (q z) → R * (-F.Z (q z)) < ‖q z‖ := by
  obtain ⟨b⟩ := System.badTimes_of_failure hf
  obtain ⟨η,hη,he⟩ := b.forbid_tests (E := E) hX (F.Z_point 0 1)
    (fun x hx => (h.coord x hx).direction) h.up.direction hR
  let d := fun z => -F.Z (q z)
  have hd : AnalyticAt ℝ d 0 := ((F.Z.analyticAt _).comp hq).fun_neg
  obtain ⟨C,_,hc⟩ := linear_at_zero (ht.prod hd) (by simp [ht₀,d,hq₀,Prod.zero_eq_mk])
  let Q := fun z => P z ∧ 0 < d z ∧ ‖q z‖ ≤ R*d z
  have hQ : FiniteTest Q := hP.and ((FiniteTest.lt analyticAt_const hd).and
    (FiniteTest.norm_le hq (analyticAt_const.fun_mul hd)))
  suffices ∀ᶠ z in 𝓝 0, ¬Q z by
    exact this.mono (fun z hz h₁ h₂ => lt_of_not_ge (fun h₃ => hz ⟨h₁,h₂,h₃⟩))
  apply he hQ hd one_pos C
  filter_upwards [hc,hr,ht.continuousAt.tendsto.eventually_lt_const
    (ht₀.trans_lt X.region.horizon_pos)] with z hcz hrz htz hz
  obtain ⟨h₁,h₂,h₃⟩ := hz
  obtain ⟨τ,hτ,hcomp⟩ := System.terminal_jump htz (hrz h₁) h₂.le h₃
  rw [Prod.norm_def] at hcz
  rw [Real.rpow_one]
  obtain ⟨h₄,h₅⟩ := max_le_iff.mp hcz
  exact ⟨h₂,τ,d z,0,hτ.trans ((le_abs_self _).trans h₄),(le_abs_self _).trans h₅,le_rfl,
    (mul_pos hη h₂).le,hcomp⟩

theorem word_terminal {w : Word m E} (hw : w.Based 0) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ z in 𝓝 0, w.Positive z → 0 < -F.Z (X.run w z 0) →
      R * (-F.Z (X.run w z 0)) < ‖X.run w z 0‖ := by
  obtain ⟨δ,hδ,hr⟩ := X.run_reachable (E := E)
  exact h.terminal hX hf (Word.finite_positive hw) (X.run0_analytic hw) (X.run_zero hw)
    hw.time.1 hw.time.2 ((hw.time.1.continuousAt.tendsto.eventually_le_const
      (hw.time.2.trans_lt hδ)).mono (fun _ hz hp => hr hp hz)) hR

end Frame.Oriented
end STLC3
