/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PushWord

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Times
open SecondOrder

variable {m n : ℕ} {X : System m} {i : Fin n → Label m} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {z : Times n × State}

structure Ready (i : Fin n → Label m) (X : System m) (z : Times n × State) : Prop where
  analytic : AnalyticAt ℝ (flow i X) z
  push : ∀ j, AnalyticAt ℝ (column i X j) (z.1,flow i X z)
  time : ∀ᶠ w in 𝓝 z, ∀ j, HasDerivAt (fun s : ℝ => flow i X (w.1+s • unit j,w.2))
    (column i X j (w.1,flow i X w)) 0

theorem ready (i : Fin n → Label m) (X : System m) :
    ∀ᶠ z in 𝓝 (0 : Times n × State), Ready i X z := by
  have hf := flow_analytic i X
  have ht := hf.continuousAt.tendsto
  rw [flow_zero] at ht
  have hp : Tendsto (fun z : Times n × State => (z.1,flow i X z)) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.prodMk_nhds ht
  filter_upwards [hf.eventually_analyticAt,
    hp.eventually (eventually_all.mpr fun j => (column_analytic i X j).eventually_analyticAt),
    (eventually_all.mpr (time_deriv i X)).eventually_nhds] with z h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

/-- One may include parameters for a moving initial state. Slot directions
leave that state fixed. -/
structure Chart (n : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  point : V → Times n × State
  e : Fin n → V
  shift : ∀ x (s : ℝ) j, point (x + s • e j) = ((point x).1 + s • unit j,(point x).2)

namespace Chart
variable (C : Chart n V)

def finish (i : Fin n → Label m) (X : System m) (x : V) := flow i X (C.point x)

def Stable (j : Fin n) (x v : V) := ∀ s : ℝ,
  tailTime j (C.point (x+s • v)).1 = tailTime j (C.point x).1

lemma stable {k j : Fin n} (h : k ≤ j) (x : V) : C.Stable j x (C.e k) := by
  intro s
  rw [C.shift]
  exact last_shift (Nat.lt_succ_of_le h) _ _

variable {C} {x : V}
structure Regular (C : Chart n V) (i : Fin n → Label m) (X : System m) (x : V) : Prop where
  point : AnalyticAt ℝ C.point x
  good : Ready i X (C.point x)

namespace Regular
variable (h : C.Regular i X x)
include h

lemma analytic : AnalyticAt ℝ (C.finish i X) x := h.good.analytic.comp h.point

theorem first :
    ∀ᶠ y in 𝓝 x, ∀ j, fderiv ℝ (C.finish i X) y (C.e j) =
      column i X j ((C.point y).1,C.finish i X y) := by
  filter_upwards [h.analytic.eventually_analyticAt,
    h.point.continuousAt.tendsto.eventually h.good.time] with y hy hp
  intro j
  apply (along_deriv hy (C.e j)).unique
  simpa only [finish,C.shift] using hp j

lemma gradient (p : Axis) (j : Fin n) :
    ∀ᶠ y in 𝓝 x, fderiv ℝ (fun u => p (C.finish i X u)) y (C.e j) =
      p (column i X j ((C.point y).1,C.finish i X y)) := by
  filter_upwards [h.analytic.eventually_analyticAt,h.first] with y hy he
  rw [← he j]
  exact DFunLike.congr_fun (p.hasFDerivAt.comp y hy.differentiableAt.hasFDerivAt).fderiv _

end Regular
end Chart

def row (i : Fin n → Label m) (X : System m) (p : Axis) (z : Times n × State) (j : Fin n) :
    Axis := p.comp ((fderiv ℝ (column i X j) z).comp (ContinuousLinearMap.inr ℝ _ _))

namespace Chart.Regular
variable {C : Chart n V} {x v : V} {j : Fin n} (h : C.Regular i X x)
include h

theorem triangle (p : Axis) (hv : C.Stable j x v) :
    hessian (fun y => p (C.finish i X y)) x v (C.e j) =
      row i X p ((C.point x).1,C.finish i X x) j (fderiv ℝ (C.finish i X) x v) := by
  have ha : AnalyticAt ℝ (fun y => p (C.finish i X y)) x :=
    (p.analyticAt _).comp h.analytic
  have hd := (along_deriv ha.fderiv v).clm_apply (hasDerivAt_const (0:ℝ) (C.e j))
  simp only [map_zero,add_zero] at hd
  have he : AnalyticAt ℝ (fun u => column i X j ((C.point x).1,u)) (C.finish i X x) :=
    (h.good.push j).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hf := he.differentiableAt.hasFDerivAt
  have hd' := along_deriv h.analytic v
  have hh := hf.comp_hasDerivAt_of_eq (0:ℝ) hd' (by simp)
  have hc := p.hasFDerivAt.comp_hasDerivAt (0:ℝ) hh
  have he' : AnalyticAt ℝ (column i X j) ((C.point x).1,C.finish i X x) := h.good.push j
  rw [slice_eq he'] at hc
  apply hd.unique
  apply hc.congr_of_eventuallyEq
  filter_upwards [(along_tendsto x v).eventually (h.gradient p j)] with s hs
  simpa only [Function.comp_apply,column,hv s] using hs

end Chart.Regular
end Times
end STLC3
