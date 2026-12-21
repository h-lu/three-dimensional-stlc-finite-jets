/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ArcClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace ArcFlow
open Division
variable {m e : ℕ} {X : System m} {v : Input m} {a : ℝ → ℝ}
    {Q : ℝ → State} {V : Field} {u : State}

def residual (Q : ℝ → State) (V : Field) (a : ℝ → ℝ) (s : ℝ) :=
  V (Q s) - a s • radial Q s

lemma residual_analytic (hQ : AnalyticAt ℝ Q 0) (hz : Q 0 = 0)
    (hV : AnalyticAt ℝ V 0) (ha : AnalyticAt ℝ a 0) :
    AnalyticAt ℝ (residual Q V a) 0 :=
  (hV.comp_of_eq hQ hz).fun_sub (ha.fun_smul (radial_analytic hQ))

namespace Clock
variable (D : Clock a)

lemma compose {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} {w : E}
    (h : Leading e g w) :
    ∃ B : Pair → E, AnalyticAt ℝ B 0 ∧ B 0 = w ∧
      ∀ᶠ z in 𝓝 (0:Pair), g (D.run z) = z.2^e • B z := by
  obtain ⟨R,hR,h₀,he⟩ := D.factor
  obtain ⟨l,ha,hl,hg⟩ := h
  refine ⟨fun z => R z ^ e • l (D.run z),(hR.fun_pow _).fun_smul
    (ha.comp_of_eq D.analytic D.zero),by simp [h₀,D.zero,hl],?_⟩
  filter_upwards [he,D.limit.eventually hg] with z hz hh
  rw [hh,smul_smul,← mul_pow,← hz]

/-- Factor the discrepancy from the actual constant-input flow in the
independent parameters of elapsed time and initial arc position. -/
theorem compare (hQ : AnalyticAt ℝ Q 0) (hz : Q 0 = 0) (hv : InCube v)
    (h : Leading e (residual Q (X.velocity v) a) u) :
    ∃ H : Pair → State, AnalyticAt ℝ H 0 ∧ H 0 = u ∧
      ∀ᶠ z in 𝓝 (0:Pair), X.evolve hv z.1 (Q z.2) - Q (D.run z) =
        (z.1*z.2^e) • H z := by
  let P := fun z : Pair => X.evolve hv z.1 (Q z.2)
  let S := fun z : Pair => Q (D.run z)
  have hp : AnalyticAt ℝ P 0 := X.evolve_comp_analytic hv (analytic_fst _)
    (hQ.comp_of_eq (analytic_snd _) rfl) rfl hz
  have hs : AnalyticAt ℝ S 0 := hQ.comp_of_eq D.analytic D.zero
  have hp₀ : P 0 = 0 := by simp [P,hz]
  have hs₀ : S 0 = 0 := by simp [S,D.zero,hz]
  obtain ⟨B,hB,h₀,hb⟩ := D.compose h
  obtain ⟨J,hJ,_,hj⟩ := Average.factor (X.velocity_analytic v)
  have ht := (hp.prod hs).continuousAt.tendsto
  rw [hp₀,hs₀] at ht
  have ha := hJ.comp_of_eq (hp.prod hs) (Prod.ext hp₀ hs₀)
  have hq := hQ.continuousAt.tendsto
  rw [hz] at hq
  have hl : Tendsto (fun z : Pair => (z.1,Q z.2)) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.prodMk_nhds (hq.comp continuousAt_snd.tendsto)
  rw [← h₀]
  apply Division.forced (hp.fun_sub hs) hB ha
  · filter_upwards [D.init,hq.eventually X.evolve_zero_time] with x he hx
    change X.evolve hv 0 (Q x) - Q (D.run (0,x)) = 0
    rw [he,hx,sub_self]
  filter_upwards [(hp.fun_sub hs).eventually_analyticAt,hl.eventually (X.evolve_deriv hv),
    D.along hQ,ht.eventually hj,hb] with z hd hp' hs' he hh
  have hw := (Division.dt_spec hd).unique (hp'.sub hs')
  change X.velocity v (P z) - X.velocity v (S z) = J (P z,S z) (P z-S z) at he
  rw [hw,← hh]
  change X.velocity v (P z) - _ = X.velocity v (S z) - _ + J (P z,S z) (P z-S z)
  rw [← he]
  abel

end Clock
end ArcFlow
end STLC3
