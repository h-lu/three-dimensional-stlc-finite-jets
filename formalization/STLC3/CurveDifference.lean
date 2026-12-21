/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Curve
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m k : ℕ} {P : Axis} {V : Field} {X : System m} {i : Label m} {v : State}

namespace Leading

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {a b : ℝ → E} {c : E} {f : E → H}

lemma difference (h : Leading k (fun s => a s - b s) c) (hf : AnalyticAt ℝ f 0)
    (ha : AnalyticAt ℝ a 0) (hb : AnalyticAt ℝ b 0) (ha₀ : a 0 = 0) (hb₀ : b 0 = 0) :
    Leading k (fun s => f (a s) - f (b s)) (fderiv ℝ f 0 c) := by
  obtain ⟨J,hJ,hJ₀,hj⟩ := Average.factor hf
  have hh : (a 0,b 0) = (0 : E × E) := Prod.ext ha₀ hb₀
  have h' := h.clm ((show AnalyticAt ℝ J (a 0,b 0) by rwa [hh]).comp (f := fun s => (a s,b s)) (ha.prod hb))
  rw [Function.comp_apply,hh,hJ₀] at h'
  have ht := (ha.prod hb).continuousAt.tendsto
  rw [hh] at ht
  exact h'.congr (EventuallyEq.symm (ht.eventually hj))

end Leading

namespace Curve
variable {G H : Curve P}

/-- A change of graph at order k+1 changes the transverse field at
order k by minus the initial speed times the leading derivative. -/
theorem b_diff (h : Leading (k+1) (fun x => G.q x - H.q x) v) (hV : AnalyticAt ℝ V 0) :
    Leading k (fun x => G.b V x - H.b V x) (-(P (V 0) • ((k+1:ℝ) • v))) := by
  have hd : Leading k (fun x => deriv G.q x - deriv H.q x) ((k+1:ℝ) • v) := by
    apply h.deriv.congr
    filter_upwards [G.analytic.eventually_analyticAt,H.analytic.eventually_analyticAt] with x hg hh
    exact (hg.differentiableAt.hasDerivAt.sub hh.differentiableAt.hasDerivAt).deriv
  have hv := (h.difference hV G.analytic H.analytic G.zero H.zero).mono (Nat.lt_succ_self k)
  have hg := ((P.analyticAt _).comp
    ((show AnalyticAt ℝ V (G.q 0) by rwa [G.zero]).comp G.analytic))
  have h₁ := (Leading.of_analytic hg).smul hd
  have h₂ := (hv.map P).smul (Leading.of_analytic H.analytic.deriv)
  rw [zero_add,Function.comp_apply,Function.comp_apply,G.zero] at h₁
  rw [add_zero,map_zero,zero_smul] at h₂
  have he := (hv.sub h₁).sub h₂
  rw [zero_sub,sub_zero] at he
  apply he.congr
  exact Eventually.of_forall fun x => by
    simp only [b,Function.comp_apply,map_sub,sub_smul,smul_sub]
    abel

theorem b_same (h : Leading (k+1) (fun x => G.q x - H.q x) v)
    (hV : AnalyticAt ℝ V 0) (hz : P (V 0) = 0) :
    Leading k (fun x => G.b V x - H.b V x) 0 := by
  simpa [hz] using b_diff h hV

lemma b_orbit_zero (L : X.Orbit P i) : ∀ᶠ x in 𝓝 (0:ℝ), L.curve.b (X.vertex i) x = 0 := by
  filter_upwards [L.tangent] with x hx
  exact sub_eq_zero.mpr hx

theorem b_orbit (L : X.Orbit P i) (h : Leading (k+1) (fun x => L.q x - G.q x) v) :
    Leading k (G.b (X.vertex i)) (X.speed P i • ((k+1:ℝ) • v)) := by
  have hh := (b_diff (G := L.curve) (H := G) h (V := X.vertex i)
    (X.velocity_analytic (corner i))).neg
  rw [neg_neg] at hh
  apply hh.congr
  filter_upwards [b_orbit_zero L] with x hx
  rw [hx,zero_sub,neg_neg]

lemma transversal (h : Leading k (fun x => G.q x - H.q x) v) : P v = 0 := by
  apply (h.map P).unique
  apply (Leading.zero k).congr
  filter_upwards [G.hit,H.hit] with x hg hh
  rw [map_sub,hg,hh,sub_self]

end Curve
end STLC3
