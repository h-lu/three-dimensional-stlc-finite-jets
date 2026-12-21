/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Division
public import STLC3.Contact
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m : ℕ} {X : System m} {P : Axis} {i : Label m}

/-- An analytic section of a single linear coordinate near zero. -/
structure Curve (P : Axis) where
  q : ℝ → State
  analytic : AnalyticAt ℝ q 0
  zero : q 0 = 0
  hit : ∀ᶠ x in 𝓝 (0:ℝ), P (q x) = x

def System.Orbit.curve (G : X.Orbit P i) : Curve P :=
  ⟨G.q,G.q_analytic,G.q_zero,G.hit⟩

namespace Curve
variable (G : Curve P) {V : Field}

lemma tendsto : Tendsto G.q (𝓝 0) (𝓝 0) := by
  simpa only [G.zero] using G.analytic.continuousAt.tendsto

lemma deriv_proj : ∀ᶠ x in 𝓝 (0:ℝ), P (deriv G.q x) = 1 := by
  filter_upwards [G.hit.eventually_nhds,G.analytic.eventually_analyticAt] with x he ha
  have hd : HasDerivAt (P ∘ G.q) 1 x := (hasDerivAt_id' _).congr_of_eventuallyEq he
  exact (P.hasFDerivAt.comp_hasDerivAt _ ha.differentiableAt.hasDerivAt).unique hd

def w (q : State) : State := q - G.q (P q)

def B (V : Field) (q : State) := V q - P (V q) • deriv G.q (P q)

def b (V : Field) (x : ℝ) := V (G.q x) - P (V (G.q x)) • deriv G.q x

lemma eq_b : ∀ᶠ x in 𝓝 (0:ℝ), G.B V (G.q x) = G.b V x := by
  filter_upwards [G.hit] with x hx
  rw [B,b,hx]

lemma proj_b : ∀ᶠ x in 𝓝 (0:ℝ), P (G.b V x) = 0 := by
  filter_upwards [G.deriv_proj] with x hx
  simp [b,hx]

lemma b_transverse {n : ℕ} {v : State} (h : Leading n (G.b V) v) : P v = 0 :=
  (h.map P).unique ((Leading.zero n).congr (EventuallyEq.symm G.proj_b))

@[simp] lemma w_zero : G.w 0 = 0 := by simp [w,G.zero]

lemma w_analytic : AnalyticAt ℝ G.w 0 := by
  have ha : AnalyticAt ℝ G.q (P 0) := by rw [map_zero]; exact G.analytic
  exact analyticAt_id.fun_sub (ha.comp (P.analyticAt _))

lemma B_analytic (h : AnalyticAt ℝ V 0) : AnalyticAt ℝ (G.B V) 0 := by
  have ha : AnalyticAt ℝ (deriv G.q) (P 0) := by rw [map_zero]; exact G.analytic.deriv
  exact h.fun_sub (((P.analyticAt _).comp h).fun_smul (ha.comp (P.analyticAt _)))

lemma b_analytic (h : AnalyticAt ℝ V 0) : AnalyticAt ℝ (G.b V) 0 := by
  have hv := (show AnalyticAt ℝ V (G.q 0) by rwa [G.zero]).comp G.analytic
  exact hv.fun_sub (((P.analyticAt _).comp hv).fun_smul G.analytic.deriv)

lemma w_deriv {f : ℝ → State} {t : ℝ} {v : State}
    (hd : HasDerivAt f v t) (ha : AnalyticAt ℝ G.q (P (f t))) :
    HasDerivAt (G.w ∘ f) (v - P v • deriv G.q (P (f t))) t :=
  hd.sub (ha.differentiableAt.hasDerivAt.scomp t (P.hasFDerivAt.comp_hasDerivAt _ hd))

lemma B_factor (hv : AnalyticAt ℝ V 0) :
    ∃ J : State → State →L[ℝ] State, AnalyticAt ℝ J 0 ∧
      ∀ᶠ q in 𝓝 (0:State), G.B V q = G.b V (P q) + J q (G.w q) := by
  obtain ⟨D,hD,_,he⟩ := Average.factor (G.B_analytic hv)
  let A := fun q => (q,G.q (P q))
  have ha : AnalyticAt ℝ A 0 := analyticAt_id.prod
    ((show AnalyticAt ℝ G.q (P 0) by rw [map_zero]; exact G.analytic).comp (P.analyticAt _))
  have ha₀ : A 0 = 0 := by simp [A,G.zero]
  have ht := ha.continuousAt.tendsto
  rw [ha₀] at ht
  have hp := P.continuous.tendsto 0
  rw [map_zero] at hp
  refine ⟨D ∘ A,(show AnalyticAt ℝ D (A 0) by rwa [ha₀]).comp ha,?_⟩
  filter_upwards [ht.eventually he,hp.eventually (G.eq_b (V := V))] with q hq hq'
  rw [← hq', add_comm]
  exact sub_eq_iff_eq_add.mp hq

end Curve

lemma System.evolve_stationary {v : Input m} (hv : InCube v) (h : X.velocity v 0 = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), X.evolve hv t 0 = 0 := by
  obtain ⟨J,hJ,_,he⟩ := Average.factor (X.velocity_analytic v)
  let f := fun t => X.evolve hv t 0
  have hf : AnalyticAt ℝ f 0 := X.evolve_comp_analytic hv analyticAt_id analyticAt_const rfl rfl
  have h₀ : f 0 = 0 := X.evolve_zero hv
  let A := fun t => (f t,(0:State))
  have ha : AnalyticAt ℝ A 0 := hf.prod analyticAt_const
  have ha₀ : A 0 = 0 := Prod.ext h₀ rfl
  have ht := ha.continuousAt.tendsto
  rw [ha₀] at ht
  apply Division.homogeneous hf ((show AnalyticAt ℝ J (A 0) by rwa [ha₀]).comp ha) h₀
  have hs : Tendsto (fun t : ℝ => (t,(0:State))) (𝓝 0) (𝓝 0) :=
    (show ContinuousAt (fun t : ℝ => (t,(0:State))) 0 by fun_prop).tendsto
  filter_upwards [hs.eventually (X.evolve_deriv hv),ht.eventually he] with t hd he'
  change X.velocity v (f t) - X.velocity v 0 = J (A t) (f t - 0) at he'
  rw [h,sub_zero,sub_zero] at he'
  exact hd.deriv.trans he'

end STLC3
