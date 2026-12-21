/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TraverseWedge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular
variable {m : ℕ} {X : System m} {i j : Label m} {x y p q : State}
  {a t r z b d u v C M D : ℝ} {Q : ℝ → State} {f g : State → ℝ}

abbrev Space := ℝ × ℝ × ℝ

def flow (X : System m) (i : Label m) (x : State) (r : ℝ) := X.evolve (corner_cube i) r x
def rate (X : System m) (i : Label m) (f : State → ℝ) (x : State) :=
  fderiv ℝ f x (X.vertex i x)

def Integral (X : System m) (i : Label m) (f : State → ℝ) :=
  ∀ᶠ p in 𝓝 (0:ℝ × State), f (flow X i p.2 p.1) = f p.2

lemma rate_analytic (X : System m) (i : Label m) (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (rate X i f) 0 :=
  analytic_eval hf.fderiv (X.velocity_analytic (corner i))

lemma Integral.stationary (hf : AnalyticAt ℝ f 0) (h : Integral X i f) :
    ∀ᶠ x in 𝓝 (0:State), rate X i f x = 0 := by
  have ht : Tendsto (fun x : State => ((0:ℝ),x)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hf.eventually_analyticAt,X.evolve_deriv_zero (corner_cube i),
    X.evolve_zero_time,ht.eventually (Filter.Eventually.eventually_nhds h)]
      with x ha hd hx he
  have hv : Tendsto (fun t : ℝ => (t,x)) (𝓝 0) (𝓝 (0,x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hz : flow X i x 0 = x := hx _
  have h₁ : HasFDerivAt f (fderiv ℝ f x) (flow X i x 0) := hz.symm ▸ ha.differentiableAt.hasFDerivAt
  have h₂ := h₁.comp_hasDerivAt (f := flow X i x) 0 hd
  exact h₂.unique ((hasDerivAt_const (0:ℝ) (f x)).congr_of_eventuallyEq (hv.eventually he))

lemma measured (X : System m) (i : Label m) (hf : AnalyticAt ℝ f 0) :
    ∀ᶠ p in 𝓝 (0:ℝ × State),
      HasDerivAt (f ∘ flow X i p.2) (rate X i f (flow X i p.2 p.1)) p.1 := by
  filter_upwards [(X.evolve_tendsto (corner_cube i)).eventually hf.eventually_analyticAt,
    X.evolve_deriv (corner_cube i)] with p ha hd
  exact ha.differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f := flow X i p.2) p.1 hd

lemma radius_deriv (hq : one.Tuple Q) (ht : Tendsto Q (𝓝[>] 0) (𝓝 0))
    (hf : AnalyticAt ℝ f 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), fderiv ℝ f (Q s) (radial Q s) = radial (f ∘ Q) s := by
  filter_upwards [ht.eventually hf.eventually_analyticAt,regular.analytic hq] with s hs hu
  have h := hs.differentiableAt.hasFDerivAt.comp_hasDerivAt s hu.differentiableAt.hasDerivAt
  rw [radial,radial,map_smul,h.deriv]

structure Coordinates where
  T : State → ℝ
  A : State → ℝ
  Z : State → ℝ
  base : T 0 = 0 ∧ A 0 = 0 ∧ Z 0 = 0
  time : AnalyticAt ℝ T 0
  axis : AnalyticAt ℝ A 0
  height : AnalyticAt ℝ Z 0

def Coordinates.read (Y : Coordinates) (q : State) : Space := (Y.T q,Y.A q,Y.Z q)

lemma Coordinates.analytic (Y : Coordinates) : AnalyticAt ℝ Y.read 0 :=
  Y.time.prod (Y.axis.prod Y.height)

@[simp] lemma Coordinates.zero (Y : Coordinates) : Y.read 0 = 0 :=
  Prod.ext Y.base.1 (Prod.ext Y.base.2.1 Y.base.2.2)

end MonotoneChart
end STLC3
