/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ConeBound
public import STLC3.CurveDifference
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Curve
variable {m : ℕ} {P : Axis} {X : System m} {V : Field} {L : Axis} {a : ℝ → ℝ}
  (G : Curve P)

/-- The second component records either x^D or zero (infinite contact).
The norm on the product controls both components. -/
def lift (a : ℝ → ℝ) (q : State) := (G.w q,a (P q))

def functional (L : Axis) : (State × ℝ) →L[ℝ] ℝ :=
  L.comp (ContinuousLinearMap.fst ℝ State ℝ)

def tangentPair (a : ℝ → ℝ) (V : Field) (x : ℝ) :=
  (G.b V x, deriv a x * P (V (G.q x)))

def Estimate (L : Axis) (a : ℝ → ℝ) (V : Field) : Prop :=
  ConeBound (functional L) a (G.tangentPair a V)

lemma lift_analytic (ha : AnalyticAt ℝ a 0) : AnalyticAt ℝ (G.lift a) 0 :=
  G.w_analytic.prod ((show AnalyticAt ℝ a (P 0) by rwa [map_zero]).comp (P.analyticAt _))

lemma lift_deriv (ha : AnalyticAt ℝ a 0) :
    ∀ᶠ x in 𝓝 (0:ℝ),
      fderiv ℝ (G.lift a) (G.q x) (V (G.q x)) = G.tangentPair a V x := by
  filter_upwards [ha.eventually_analyticAt,G.analytic.eventually_analyticAt,G.hit] with x ha' hg hx
  have hd : HasFDerivAt (G.q ∘ P)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv G.q x)).comp P) (G.q x) := by
    have hg' : HasDerivAt G.q (deriv G.q x) (P (G.q x)) := by
      rw [hx]; exact hg.differentiableAt.hasDerivAt
    exact hg'.hasFDerivAt.comp _ P.hasFDerivAt
  have hd' : HasFDerivAt (a ∘ P) (deriv a x • P) (G.q x) := by
    have ha'' : HasDerivAt a (deriv a x) (P (G.q x)) := by
      rw [hx]; exact ha'.differentiableAt.hasDerivAt
    exact ha''.comp_hasFDerivAt _ P.hasFDerivAt
  have he := (((hasFDerivAt_id (G.q x)).sub hd).prodMk hd').fderiv
  exact DFunLike.congr_fun he (V (G.q x))

lemma estimate_lift (ha : AnalyticAt ℝ a 0) (hv : AnalyticAt ℝ V 0)
    (h : G.Estimate L a V) :
    ConeBound (functional L) (G.lift a) (fun q => fderiv ℝ (G.lift a) q (V q)) := by
  apply ConeBound.off_curve (P := P) (b := a)
    (analytic_eval (G.lift_analytic ha).fderiv hv) G.tendsto
  · exact ConeBound.congr h (EventuallyEq.symm (G.lift_deriv ha))
  · intro q
    exact le_max_left _ _
  · intro q
    exact le_max_right _ _

/-- A one-dimensional family of estimates for the finite vertex fields
obstructs controllability for the full original input cube. -/
theorem obstruction (ha : AnalyticAt ℝ a 0) (ha₀ : a 0 = 0)
    (he : ∀ i, G.Estimate L a (X.vertex i)) : ¬X.STLC := by
  intro hst
  have h₀ : G.lift a 0 = 0 := by simp [lift,ha₀]
  have hh := hst.coneBound (G.lift_analytic ha) h₀
    (fun i => G.estimate_lift ha (X.velocity_analytic (corner i)) (he i))
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := P.toLinearMap) (by simp [State]))
  change P v = 0 at hv
  have hx : ∃ w : State, w ≠ 0 ∧ P w = 0 ∧ L w ≤ 0 := by
    rcases le_total (L v) 0 with h|h
    · exact ⟨v,hv',hv,h⟩
    · exact ⟨-v,neg_ne_zero.mpr hv',by simp [hv],by simpa⟩
  obtain ⟨w,hw,hp,hl⟩ := hx
  have ht : Tendsto (fun t : ℝ => t • w) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun t : ℝ => t • w) 0 by fun_prop).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨t,hpos,ht'⟩ := (Eventually.and (self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)) (ht.eventually hh)).exists
  change 0 < t at hpos
  have hfst : (G.lift a (t • w)).1 = t • w := by simp [lift,Curve.w,hp,G.zero]
  have hn : functional L (G.lift a (t • w)) ≤ 0 := by
    change L (G.lift a (t • w)).1 ≤ 0
    rw [hfst,map_smul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le hl
  exact smul_ne_zero hpos.ne' hw (hfst.symm.trans (congrArg Prod.fst (ht' hn)))

end Curve
end STLC3
