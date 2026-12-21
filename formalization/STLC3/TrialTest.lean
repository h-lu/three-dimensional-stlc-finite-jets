/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Trial

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Times

variable {m n : ℕ} {i : Fin n → Label m} {X : System m} {F : Frame} {j : Label m}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E → State} {g : E → (Plane →L[ℝ] ℝ)} {l ε : E → ℝ} {ρ d : E → Times n}

lemma sum_analytic (hd : AnalyticAt ℝ d 0) :
    AnalyticAt ℝ (fun z => ∑ k, d z k) 0 := by
  have h := ((chargeMap 1 : Times n →L[ℝ] ℝ).analyticAt _).comp hd
  simpa only [Function.comp_def,chargeMap_apply,charge,Pi.one_apply,one_mul] using h

lemma terminal_analytic (hq : AnalyticAt ℝ q 0) (hg : AnalyticAt ℝ g 0)
    (hd : AnalyticAt ℝ d 0) (h₀ : q 0 = 0) (hd₀ : d 0 = 0) :
    AnalyticAt ℝ (fun z => F.normal (g z) (X.vertex j (endpoint i X (q z) (d z)))) 0 := by
  have he : AnalyticAt ℝ (fun z => endpoint i X (q z) (d z)) 0 :=
    (pair_zero i X).comp_of_eq (hq.prod hd) (by simp [h₀,hd₀])
  have hv := (show AnalyticAt ℝ (X.vertex j) 0 from X.velocity_analytic _).comp_of_eq
    he (by simpa only [h₀,hd₀,endpoint] using X.run_zero (slots_based i))
  change AnalyticAt ℝ (fun z => F.Z (X.vertex j (endpoint i X (q z) (d z))) -
    g z (F.P (X.vertex j (endpoint i X (q z) (d z))))) 0
  exact ((F.Z.analyticAt _).comp hv).fun_sub
    (analytic_eval hg ((F.P.analyticAt _).comp hv))

theorem trial_test (hq : AnalyticAt ℝ q 0) (hg : AnalyticAt ℝ g 0)
    (hl : AnalyticAt ℝ l 0) (hr : AnalyticAt ℝ ρ 0) (hd : AnalyticAt ℝ d 0)
    (hε : AnalyticAt ℝ ε 0) (h₀ : q 0 = 0) (hd₀ : d 0 = 0) :
    FiniteTest (fun z => Trial F i X j (l z) (ρ z) (q z) (g z) (d z) (ε z)) := by
  have he : AnalyticAt ℝ (pairEnd i X) (q 0,d 0) := by rw [h₀,hd₀]; exact pair_zero _ _
  have ht := terminal_analytic (F := F) (i := i) (X := X) (j := j) hq hg hd h₀ hd₀
  have hb := FiniteTest.all (fun k => FiniteTest.lt
    (hl.fun_mul (((ContinuousLinearMap.proj k : Times n →L[ℝ] ℝ).analyticAt _).comp hr))
    (hε.fun_mul ht.neg))
  have hp := (FiniteTest.lt (analyticAt_const (v := 0)) hl).and (FiniteTest.lt hl hε)
  apply (hp.and ((FiniteTest.lt (sum_analytic hd) hε).and ((FiniteTest.norm_lt hq hε).and
    ((critical_test (F := F) he hq hg hl hr hd).and
      ((marginal_test (F := F) he hq hg hl hr hd).and hb))))).congr
  exact Eventually.of_forall (fun _ => ⟨fun ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ =>
    ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩, fun h => ⟨h.price,h.time,h.source,h.critical,h.marginal,h.terminal⟩⟩)

end Times
end STLC3
