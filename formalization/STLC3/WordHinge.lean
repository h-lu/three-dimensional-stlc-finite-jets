/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WordChart

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open SecondOrder

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Differentiate an active stationarity identity with both the terminal
normal and the reference parameter varying. -/
lemma hessian_charge {Φ : V → State} {p : ℝ → Axis} {u : ℝ → V} {l : ℝ → ℝ}
    {s : ℝ} {d : V} {w : Axis} {a : ℝ}
    (h : AnalyticAt ℝ Φ (u s)) (v : V)
    (hu : HasDerivAt u d s) (hp : HasDerivAt p w s) (hl : HasDerivAt l a s)
    (he : ∀ᶠ r in 𝓝 s, p r (fderiv ℝ Φ (u r) v) = -l r) :
    hessian (fun y => p s (Φ y)) (u s) d v + w (fderiv ℝ Φ (u s) v) = -a := by
  have hf := (h.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hu).clm_apply
    (hasDerivAt_const s v)
  simp only [map_zero,add_zero] at hf
  have hc := hp.clm_apply hf
  have h₁ := hc.unique (hl.neg.congr_of_eventuallyEq he)
  have ha : AnalyticAt ℝ (fun y => p s (Φ y)) (u s) := ((p s).analyticAt _).comp h
  have hg := ((ha.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hu).clm_apply
    (hasDerivAt_const s v))
  simp only [map_zero,add_zero] at hg
  have hd := (p s).hasFDerivAt.comp_hasDerivAt s hf
  have he' := hg.unique (hd.congr_of_eventuallyEq (by
    filter_upwards [hu.continuousAt.tendsto.eventually h.eventually_analyticAt] with t ht
    exact DFunLike.congr_fun ((p s).hasFDerivAt.comp _ ht.differentiableAt.hasFDerivAt).fderiv v))
  rw [hessian,he']
  simpa only [add_comm,Function.comp_apply] using h₁

namespace Times
variable {n m : ℕ} {C : Chart n V} {x : V} {i : Fin n → Label m} {X : System m}

def Chart.Regular.data (h : C.Regular i X x) (F : Frame) (L : Plane →L[ℝ] ℝ)
    {v : V} (hv : ∀ j, C.Stable j x v) (speed : Times n) : Hinge.Data (Fin n) V where
  D := fderiv ℝ (C.finish i X) x
  H := F.H L (C.finish i X) x
  start := v
  e := C.e
  ξ := row i X (F.normal L) ((C.point x).1,C.finish i X x)
  speed := speed
  symm := F.H_symm L h.analytic
  initial j := h.triangle _ (hv j)
  triangle _ _ hk := h.triangle _ (C.stable hk x)

lemma unit_sum (v : Times n) : (∑ j, v j • unit j) = v := by
  ext k
  simp [Finset.sum_apply,unit_apply]

def fixed (n : ℕ) (a : State) : Chart n (Times n) where
  point t := (t,a)
  e := unit
  shift _ _ _ := rfl

lemma fixed_stable (t : Times n) (a : State) (j : Fin n) :
    (fixed n a).Stable j t 0 := by intro s; simp

lemma Ready.fixed {t : Times n} {a : State} (h : Ready i X (t,a)) :
    (Times.fixed n a).Regular i X t := ⟨analyticAt_id.prod analyticAt_const,h⟩

def Ready.data {t : Times n} {a : State} (h : Ready i X (t,a)) (F : Frame)
    (L : Plane →L[ℝ] ℝ) (speed : Times n) : Hinge.Data (Fin n) (Times n) :=
  h.fixed.data F L (fixed_stable t a) speed

lemma Ready.whole {t : Times n} {a : State} (h : Ready i X (t,a)) (F : Frame)
    (L : Plane →L[ℝ] ℝ) (speed : Times n) : (h.data F L speed).whole = speed := by
  change 0 + (∑ j, speed j • unit j) = speed
  rw [zero_add,unit_sum]

end Times
end STLC3
