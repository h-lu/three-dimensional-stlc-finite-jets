/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Motion
public import STLC3.MixedResidual
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion

variable {ι : Type*} [Fintype ι] {m : ℕ} {v : ι → Input m}
    {a : Coeff ι} {X : System m}

lemma driver_analytic (hv : ∀ i, InCube (v i)) : AnalyticAt ℝ (driver hv) 0 :=
  ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := Coeff ι) (F := Driver m) (driver hv) (0 : Coeff ι)

lemma idle (hv : ∀ i, InCube (v i)) (X : System m) :
    ∀ᶠ x in 𝓝 (0:State), path hv X (0,x) = System.constantPath x := by
  have ht : Tendsto (fun x : State => ((0:Driver m),x)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually X.response.solve] with x hx
  unfold path
  simp only [map_zero]
  change X.response.value (0,x) = System.constantPath x + (0:Driver m) _ at hx
  simpa using hx

def Slow (X : System m) (v : ι → Input m) (a : Coeff ι) :=
  ∀ i, X.velocity (v i) 0 = 0 ∨ a i = 0

lemma slow_zero (hv : ∀ i, InCube (v i)) (X : System m) :
    ∀ᶠ a in 𝓝 (0:Coeff ι), Slow X v a → path hv X (a,0) = 0 := by
  have hd := (driver_analytic hv).continuousAt.tendsto
  rw [map_zero] at hd
  have ht : Tendsto (fun a => (driver hv a,(0:PathSpace))) (𝓝 0) (𝓝 0) :=
    hd.prodMk_nhds tendsto_const_nhds
  have hb := X.response.subst.self_of_nhds
  filter_upwards [ht.eventually X.response.recover] with a ha hs
  apply ha 0
  have he (t : ℝ) : ∑ i, atTime a i t • combine (v i)
      (X.response.lift 0 (projIcc 0 1 zero_le_one t)) = 0 := by
    rw [hb]
    apply Finset.sum_eq_zero
    intro i _
    change atTime a i t • X.velocity (v i) 0 = 0
    rcases hs i with h|h
    · rw [h,smul_zero]
    · simp [atTime,h]
  change (0 : PathSpace) - (driver hv a) (X.response.lift 0) = System.constantPath 0
  ext t : 1
  simp [driver_eval,he]

def rhs (v : ι → Input m) (X : System m) (a : Coeff ι) (q : PathSpace) (t : ℝ) :=
  ∑ i, atTime a i t • X.velocity (v i) (Average.extPath q t)

/-- The equation before using the nonnegative time change, also valid
for small signed coefficients. -/
theorem integral (hv : ∀ i, InCube (v i)) (X : System m) :
    ∀ᶠ z in 𝓝 (0:Coeff ι × State), ∀ t : UnitTime,
      path hv X z t = z.2 + ∫ s in (0:ℝ)..t.val, rhs v X z.1 (path hv X z) s := by
  have hn := ((driver_analytic hv).comp (f := Prod.fst) (x := (0:Coeff ι × State))
    (analytic_fst _)).prod (analytic_snd _)
  have ht : Tendsto (fun z : Coeff ι × State => (driver hv z.1,z.2)) (𝓝 0) (𝓝 0) := by
    have h := hn.continuousAt.tendsto
    simp only [Function.comp_apply,Prod.fst_zero,Prod.snd_zero,map_zero,← Prod.zero_eq_mk] at h
    exact h
  have hc := (path_analytic hv X).continuousAt.tendsto
  rw [path_zero] at hc
  filter_upwards [ht.eventually X.response.solve,hc.eventually X.response.subst] with z hz hs t
  change path hv X z = System.constantPath z.2 + driver hv z.1 (X.response.lift (path hv X z)) at hz
  have h := congrArg (fun p : PathSpace => p t) hz
  simp only [ContinuousMap.add_apply,driver_eval,hs] at h
  exact h

end Motion
end STLC3
