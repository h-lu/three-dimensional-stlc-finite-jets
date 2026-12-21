/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Slice

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Times
open Quadratic SecondOrder

variable {m n : ℕ} {i : Fin n → Label m} {X : System m} {F : Frame}
    {t : Times n} {a : State}

def pairEnd (i : Fin n → Label m) (X : System m) (z : State × Times n) :=
  endpoint i X z.1 z.2

theorem pair_zero (i : Fin n → Label m) (X : System m) :
    AnalyticAt ℝ (pairEnd i X) 0 :=
  (X.run_analytic (slots_based i)).comp_of_eq ((analytic_snd _).prod (analytic_fst _)) rfl

lemma scalar_analytic (he : AnalyticAt ℝ (pairEnd i X) (a,t)) (L : Plane →L[ℝ] ℝ) :
    AnalyticAt ℝ (scalarEnd F i X) ((a,L),t) := by
  have hp := he.comp (x := ((a,L),t))
    (f := fun z : (State × (Plane →L[ℝ] ℝ)) × Times n => (z.1.1,z.2))
    (((analytic_fst _).comp (analytic_fst _)).prod (analytic_snd _))
  change AnalyticAt ℝ (fun z => F.Z (endpoint i X z.1.1 z.2) -
    z.1.2 (F.P (endpoint i X z.1.1 z.2))) ((a,L),t)
  exact ((F.Z.analyticAt _).comp hp).fun_sub
    (analytic_eval ((analytic_snd _).comp (analytic_fst _)) ((F.P.analyticAt _).comp hp))

/-- The necessary duration conditions of a true optimizer are finite
analytic sign tests, including all two-sided active variations. -/
theorem critical_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E → State} {g : E → (Plane →L[ℝ] ℝ)} {l : E → ℝ} {ρ d : E → Times n}
    (he : AnalyticAt ℝ (pairEnd i X) (q 0,d 0))
    (hq : AnalyticAt ℝ q 0) (hg : AnalyticAt ℝ g 0)
    (hl : AnalyticAt ℝ l 0) (hr : AnalyticAt ℝ ρ 0) (hd : AnalyticAt ℝ d 0) :
    FiniteTest (fun z => Critical F i X (l z) (ρ z) (q z) (g z) (d z)) := by
  let Z := fun z => ((q z,g z),d z)
  have hz : AnalyticAt ℝ Z 0 := (hq.prod hg).prod hd
  have ha : AnalyticAt ℝ (scalarEnd F i X) (Z 0) := scalar_analytic he _
  let B := fun z => fderiv ℝ (fun v => scalarEnd F i X ((q z,g z),v)) (d z) +
    l z • chargeMap (ρ z)
  have hb : LinearFamily B := by
    intro u hu
    exact ((slice_linear ha hz) u hu).fun_add (hl.fun_smul (charge_family hr u hu))
  have hp : FiniteTest (fun z => ∀ j, 0 ≤ d z j) :=
    FiniteTest.all (fun j => FiniteTest.le analyticAt_const
      (((ContinuousLinearMap.proj j : Times n →L[ℝ] ℝ).analyticAt _).comp hd))
  have h₁ : LinearFamily (fun z => F.horizontalDeriv (endpoint i X (q z)) (d z)) := by
    intro u hu
    exact (F.P.analyticAt _).comp (slice_linear (z := fun z => (q z,d z)) he (hq.prod hd) u hu)
  have h₂ : BilinearFamily (fun z => F.H (g z) (endpoint i X (q z)) (d z)) :=
    slice_bilinear ha hz
  apply (hp.and ((active_test hd hb).and (active_kernel_test hd h₁ h₂))).congr
  filter_upwards [(hq.prod hd).continuousAt.tendsto.eventually he.eventually_analyticAt] with z h
  have heq (v) : B z v = gradient (scalarEnd F i X) v (Z z) + l z * charge (ρ z) v := by
    simp only [B,add_apply,smul_apply,smul_eq_mul,chargeMap_apply]
    rfl
  exact ⟨fun ⟨h₀,h₁,h₂⟩ => ⟨h₀,h,fun v hv => (heq v).symm.trans (h₁ v hv),h₂⟩,
    fun hc => ⟨hc.pos,fun v hv => (heq v).trans (hc.first v hv),hc.second⟩⟩

end Times
end STLC3
