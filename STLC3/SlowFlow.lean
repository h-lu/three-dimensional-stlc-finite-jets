/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Curve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Curve
open Division
variable {m e : ℕ} {P : Axis} {X : System m} {i : Label m} {v : State}
  (G : Curve P) (X : System m) (i : Label m)

def middle (p : Pair) := X.evolve (corner_cube i) p.1 (G.q p.2)

lemma middle_analytic : AnalyticAt ℝ (G.middle X i) 0 :=
  X.evolve_comp_analytic (corner_cube i) (analytic_fst _)
    (G.analytic.comp (f := Prod.snd) (analytic_snd _)) rfl G.zero

@[simp] lemma middle_zero : G.middle X i 0 = 0 := by simp [middle,G.zero]

lemma middle_tendsto : Tendsto (G.middle X i) (𝓝 0) (𝓝 0) := by
  simpa only [middle_zero] using (G.middle_analytic X i).continuousAt.tendsto

lemma middle_initial : ∀ᶠ x in 𝓝 (0:ℝ), G.middle X i (0,x) = G.q x := by
  filter_upwards [G.tendsto.eventually X.evolve_zero_time] with x hx
  exact hx _

lemma middle_proj : ∀ᶠ x in 𝓝 (0:ℝ), P (G.middle X i (0,x)) = x := by
  filter_upwards [G.middle_initial X i,G.hit] with x hx hh
  rwa [hx]

lemma middle_proj_tendsto : Tendsto (P ∘ G.middle X i) (𝓝 0) (𝓝 0) := by
  simpa only [Function.comp_apply,middle_zero,map_zero] using
    ((P.analyticAt _).comp (G.middle_analytic X i)).continuousAt.tendsto

lemma w_middle_analytic : AnalyticAt ℝ (G.w ∘ G.middle X i) 0 :=
  (show AnalyticAt ℝ G.w (G.middle X i 0) by rw [middle_zero]; exact G.w_analytic).comp
    (G.middle_analytic X i)

lemma w_middle_deriv : ∀ᶠ p in 𝓝 (0 : Pair),
    dt (G.w ∘ G.middle X i) p = G.B (X.vertex i) (G.middle X i p) := by
  have ht : Tendsto (fun p : Pair => (p.1,G.q p.2)) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.prodMk_nhds (G.tendsto.comp continuousAt_snd.tendsto)
  filter_upwards [ht.eventually (X.evolve_deriv (corner_cube i)),
    (G.w_middle_analytic X i).eventually_analyticAt,
    (G.middle_proj_tendsto X i).eventually G.analytic.eventually_analyticAt] with p hd ha hb
  exact (dt_spec ha).unique (G.w_deriv hd hb)

variable {X i}

lemma proj_factor (hz : X.vertex i 0 = 0) :
    ∃ R : Pair → ℝ, AnalyticAt ℝ R 0 ∧ R 0 = 1 ∧
      ∀ᶠ p in 𝓝 (0 : Pair), P (G.middle X i p) = p.2 * R p := by
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), (P ∘ G.middle X i) (t,0) = 0 := by
    filter_upwards [System.evolve_stationary (X := X) (corner_cube i) hz] with t ht
    simp [middle,G.zero,ht]
  obtain ⟨R,hr,hr₀,he⟩ := last ((P.analyticAt _).comp (G.middle_analytic X i)) hs
  refine ⟨R,hr,?_,he⟩
  have hi : HasDerivAt (fun x => (P ∘ G.middle X i) (0,x)) 1 0 :=
    (hasDerivAt_id' _).congr_of_eventuallyEq (G.middle_proj X i)
  exact hr₀.trans hi.deriv

/-- Joint analytic factorization for the vanishing field inserted at a
point on the graph. The time and the horizontal coordinate are independent. -/
theorem w_factor (hz : X.vertex i 0 = 0) (h : Leading e (G.b (X.vertex i)) v) :
    ∃ H : Pair → State, AnalyticAt ℝ H 0 ∧ H 0 = v ∧ ∀ᶠ p in 𝓝 (0 : Pair),
      G.w (G.middle X i p) = (p.1*p.2^e) • H p := by
  obtain ⟨R,hR,hR₀,hp⟩ := G.proj_factor hz
  obtain ⟨J,hJ,he⟩ := G.B_factor (V := X.vertex i) (X.velocity_analytic _)
  obtain ⟨b,hb,hb₀,hb'⟩ := h
  let M := G.middle X i
  have hm := G.middle_analytic X i
  have hm₀ : M 0 = 0 := G.middle_zero X i
  let B := fun p : Pair => (R p)^e • b (P (M p))
  have hB : AnalyticAt ℝ B 0 := (hR.fun_pow e).fun_smul
    ((show AnalyticAt ℝ b (P (M 0)) by rwa [hm₀,map_zero]).comp (f := P ∘ M) ((P.analyticAt _).comp hm))
  have hB₀ : B 0 = v := by simp [B,hR₀,hm₀,hb₀]
  have ha : AnalyticAt ℝ (J ∘ M) 0 := (show AnalyticAt ℝ J (M 0) by rwa [hm₀]).comp hm
  rw [← hB₀]
  apply forced (G.w_middle_analytic X i) hB ha
  · filter_upwards [G.middle_initial X i,G.hit] with x hx hh
    simp only [Function.comp_apply,w,hx,hh,sub_self]
  · filter_upwards [G.w_middle_deriv X i,(G.middle_tendsto X i).eventually he,
      (G.middle_proj_tendsto X i).eventually hb',hp] with p hd hx hb'' hr
    simp only [Function.comp_apply] at hb''
    rw [hd,hx,hb'']
    change (P (M p))^e • b (P (M p)) + _ = p.2^e • (R p ^ e • b (P (M p))) + _
    rw [smul_smul,← mul_pow,← hr]
    rfl


theorem inserted (hz : X.vertex i 0 = 0) (h : Leading e (G.b (X.vertex i)) v) (c : ℝ) :
    Leading 2 (fun s => P (G.middle X i (s,c*s^2))) c ∧
    Leading (2*e+1) (fun s => G.w (G.middle X i (s,c*s^2))) (c^e • v) := by
  let A := fun s : ℝ => (s,c*s^2)
  have ha : AnalyticAt ℝ A 0 := analyticAt_id.prod (Leading.pow 2 c).analytic
  have ha₀ : A 0 = 0 := by simp [A]
  have ht := ha.continuousAt.tendsto
  rw [ha₀] at ht
  obtain ⟨R,hR,hR₀,hr⟩ := G.proj_factor hz
  obtain ⟨H,hH,hH₀,hh⟩ := G.w_factor hz h
  constructor
  · refine ⟨fun s => c * R (A s),
      analyticAt_const.fun_mul ((show AnalyticAt ℝ R (A 0) by rwa [ha₀]).comp ha),
      by simp [ha₀,hR₀],?_⟩
    filter_upwards [ht.eventually hr] with s hs
    change P (G.middle X i (A s)) = _
    rw [hs,smul_eq_mul]
    simp only [A]
    ring
  · refine ⟨fun s => c^e • H (A s),
      analyticAt_const.fun_smul ((show AnalyticAt ℝ H (A 0) by rwa [ha₀]).comp ha),
      by simp [ha₀,hH₀],?_⟩
    filter_upwards [ht.eventually hh] with s hs
    change G.w (G.middle X i (A s)) = _
    rw [hs,smul_smul]
    congr 1
    simp only [A,mul_pow,pow_mul,pow_succ]
    ring

end Curve
end STLC3
