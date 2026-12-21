/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AxisMatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Turn
variable {m k : ℕ} {X : System m} {j : Label m} {F : Frame}
  {L : Axis} {Q : ℝ → State} {V : Field} {t : ℝ → ℝ}
  {u : State} {x y : Plane} {s : ℝ}

def offset (Q : ℝ → State) (X : System m) (j : Label m) (t : ℝ → ℝ) (s : ℝ) :=
  Q s - axis X j t s
def drift (Q : ℝ → State) (V : Field) (t : ℝ → ℝ) (s : ℝ) :=
  radial Q s - radial t s • V (Q s)

lemma offset_analytic (X : System m) (j : Label m)
    (hq : AnalyticAt ℝ Q 0) (ha : AnalyticAt ℝ t 0) (ht : t 0 = 0) :
    AnalyticAt ℝ (offset Q X j t) 0 :=
  hq.fun_sub (axis_analytic X j ha ht)

lemma offset_zero (X : System m) (j : Label m)
    (hz : Q 0 = 0) (ht : t 0 = 0) : offset Q X j t 0 = 0 := by
  rw [offset,hz,axis_zero X j ht,sub_zero]

lemma radial_offset (X : System m) (j : Label m)
    (hq : AnalyticAt ℝ Q 0) (ha : AnalyticAt ℝ t 0) (ht : t 0 = 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), radial (offset Q X j t) s =
      radial Q s - radial t s • X.vertex j (axis X j t s) := by
  have hl := (ha.prod (analyticAt_const (v := (0:State)))).continuousAt.tendsto
  rw [ht] at hl
  filter_upwards [hl.eventually (X.evolve_deriv (corner_cube j)),
    ha.eventually_analyticAt,hq.eventually_analyticAt] with s hs hu hv
  have hm : HasDerivAt (axis X j t) (deriv t s • X.vertex j (axis X j t s)) s :=
    hs.scomp s hu.differentiableAt.hasDerivAt
  have hm' : HasDerivAt (offset Q X j t)
      (deriv Q s - deriv t s • X.vertex j (axis X j t s)) s :=
    hv.differentiableAt.hasDerivAt.sub hm
  simp only [radial,hm'.deriv,smul_sub,smul_smul,smul_eq_mul]

lemma drift_leading (hq : AnalyticAt ℝ Q 0) (hz : Q 0 = 0)
    (ha : AnalyticAt ℝ t 0) (ht : t 0 = 0)
    (h : Leading k (offset Q X j t) u) (hk : 0 < k) :
    Leading k (drift Q (X.vertex j) t) ((k:ℝ) • u) := by
  have hv := Leading.difference (a := Q) (b := axis X j t) h
    (X.velocity_analytic (corner j)) hq (axis_analytic X j ha ht) hz (axis_zero X j ht)
  have hc := (Leading.of_analytic (radial_analytic ha)).smul hv
  rw [zero_add,radial_zero,zero_smul] at hc
  have he := (h.euler hk).sub hc
  rw [sub_zero] at he
  apply he.congr
  filter_upwards [radial_offset X j hq ha ht] with s hs
  simp only [hs,smul_sub,drift,System.vertex]
  abel

lemma single (X : System m) (j : Label m) {T : ℝ} (h : s ∈ Icc 0 T) :
    X.evolve (corner_cube j) s 0 ∈ X.paths 1 T :=
  ⟨[(j,fun _ => s)],le_rfl,by simp [Word.Positive,h.1],by simpa using h.2,rfl⟩

lemma both_directions (X : System m) (j : Label m) {T U : ℝ}
    (hT : 0 < T) (hU : 0 < U) (ha : AnalyticAt ℝ t 0) (ht : t 0 = 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), (0 ≤ t s → axis X j t s ∈ X.paths 1 T) ∧
      (t s ≤ 0 → axis X j t s ∈ X.opposite.paths 1 U) := by
  have hl := ha.continuousAt.tendsto
  rw [ht] at hl
  have hr := hl.neg
  rw [neg_zero] at hr
  have hp : Tendsto (fun s => (-t s,(0:State))) (𝓝 0) (𝓝 0) :=
    hr.prodMk_nhds tendsto_const_nhds
  filter_upwards [hl.eventually_le_const hT,hr.eventually_le_const hU,
    hp.eventually (X.opposite_evolve (corner_cube j))] with s hs hu he
  refine ⟨fun h => single X j ⟨h,hs⟩,fun h => ?_⟩
  have hh := single X.opposite j ⟨neg_nonneg.mpr h,hu⟩
  simp only [neg_neg] at he
  rwa [he] at hh
end Turn
end STLC3
