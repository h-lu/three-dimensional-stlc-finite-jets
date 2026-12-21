/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UniformTaylor
public import STLC3.Concatenation
public import STLC3.Vertices
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


lemma analytic_scale_first {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (A : E) :
    AnalyticAt ℝ (fun p : ℝ × H => (p.1 • A, p.2)) 0 :=
  ((analytic_fst _).smul analyticAt_const).prod (analytic_snd _)

lemma scale_first_zero {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] (A : E) : ((0 : ℝ) • A, (0 : H)) = (0 : E × H) := by simp

def finish : UnitTime := ⟨1, right_mem_Icc.mpr zero_le_one⟩

namespace System

variable {m : ℕ} (X : System m) {v : Input m} (hv : InCube v)

/-- Analytic continuation at the origin for the endpoint under a fixed normalized
signal. Only positive durations have the forward-control interpretation. -/
def endpoint (w : Signal m) (T : ℝ) (a : State) :=
  X.response.value (T • w.driver, a) finish

lemma endpoint_analytic (w : Signal m) :
    AnalyticAt ℝ (Function.uncurry (X.endpoint w)) 0 := by
  have hg := analytic_scale_first (H := State) w.driver
  have he : ((0 : ℝ) • w.driver, (0:State)) = (0 : Param m) := scale_first_zero (H := State) w.driver
  have hr : AnalyticAt ℝ X.response.value (((0 : ℝ) • w.driver, (0:State)) : Param m) := by
    rw [he]; exact X.response.analytic
  exact ((ContinuousMap.evalCLM ℝ (M := State) finish).analyticAt _).comp (hr.comp (f := fun p : ℝ × State => (p.1 • w.driver, p.2)) hg)

lemma endpoint_zero (w : Signal m) : X.endpoint w 0 0 = 0 := by
  have he : ((0 : ℝ) • w.driver, (0:State)) = (0 : Param m) := scale_first_zero (H := State) w.driver
  rw [endpoint, he, X.response.zero]
  rfl

lemma endpoint_uniform :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {T : ℝ} {a : State} {w : Signal m} {q : ℝ → State},
      0 ≤ T → T ≤ δ → ‖a‖ ≤ δ → X.Solves w.val a T q →
        X.endpoint (w.dilate T) T a = q T := by
  obtain ⟨δ, hδ, he⟩ := X.response.uniform
  refine ⟨δ, hδ, ?_⟩
  intro T a w q hT ht ha hq
  rw [endpoint, he hT ht ha hq]
  change q (T*1) = q T
  rw [mul_one]

def evolve (T : ℝ) (a : State) : State := X.endpoint (Signal.constant v hv) T a

theorem evolve_analytic : AnalyticAt ℝ (Function.uncurry (X.evolve hv)) 0 :=
  X.endpoint_analytic _

@[simp] theorem evolve_zero : X.evolve hv 0 0 = 0 := X.endpoint_zero _

lemma evolve_actual :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {T : ℝ} {a : State} {v : Input m} (hv : InCube v)
      {q : ℝ → State}, 0 ≤ T → T ≤ δ → ‖a‖ ≤ δ → X.Solves (fun _ => v) a T q →
        X.evolve hv T a = q T := by
  obtain ⟨δ, hδ, he⟩ := X.endpoint_uniform
  refine ⟨δ, hδ, ?_⟩
  intro T a v hv q hT ht ha hq
  exact he (w := Signal.constant v hv) hT ht ha hq

lemma evolve_path (B : Region X) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {a : State} {v : Input m} (hv : InCube v), ‖a‖ ≤ δ →
      ∃ q : ℝ → State, X.Solves (fun _ => v) a δ q ∧
        (∀ s ∈ Icc 0 δ, ‖q s‖ ≤ B.r) ∧ ∀ s ∈ Icc 0 δ, X.evolve hv s a = q s := by
  obtain ⟨d, hd, he⟩ := X.evolve_actual
  let δ := min d (min (B.horizon/2) (B.r/2))
  have hδ : 0 < δ := lt_min hd (lt_min (half_pos B.horizon_pos) (half_pos B.rpos))
  have h₁ : δ ≤ d := min_le_left _ _
  have h₂ : δ < B.horizon :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self B.horizon_pos)
  have h₃ : δ ≤ B.r/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, ?_⟩
  intro a v hv ha
  obtain ⟨q, hq, hb⟩ := B.solve hδ.le ((Signal.constant v hv).admissible _)
    (B.short h₂ (ha.trans h₃)).le (B.short_lip h₂)
  refine ⟨q, hq, hb, ?_⟩
  intro s hs
  exact he hv hs.1 (hs.2.trans h₁) (ha.trans h₁) (hq.restrict hs)

lemma evolve_zero_time :
    ∀ᶠ a in 𝓝 (0 : State), ∀ {v : Input m} (hv : InCube v), X.evolve hv 0 a = a := by
  obtain ⟨δ, hδ, he⟩ := X.evolve_path X.region
  filter_upwards [closedBall_mem_nhds (0 : State) hδ] with a ha
  intro v hv
  obtain ⟨q, hq, _, hh⟩ := he hv (a := a) (by simpa using ha)
  exact (hh 0 (left_mem_Icc.mpr hδ.le)).trans hq.initial

end System
end STLC3
