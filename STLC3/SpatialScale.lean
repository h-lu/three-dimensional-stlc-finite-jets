/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ComparableAxial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector.PlaneWeight
open Taylor Polynomial
variable {w : PlaneWeight} {δ L k l : ℕ} {f : ℝ × ℝ → ℝ} {p q : ℝ[X]} {a b : ℝ}
open MonotoneChart
variable {t K : ℕ} {v : Space} {A : Space → ℝ} {U : ℝ × Space → ℝ}

def Ground (t : ℕ) (v : Space) := t = 0 ∨ v.2.2 = 0

def foot (v : Space) : Plane := (v.1,v.2.1)
def traceAt (A : Space → ℝ) (p : Plane) := A (p.1,p.2,0)

def zoom (w : PlaneWeight) (t L : ℕ) (z : ℝ × Space) : Space :=
  (z.1^w.x*z.2.1,z.1^w.y*z.2.2.1,z.1^(L-t)*z.2.2.2)

lemma foot_an (v : Space) : AnalyticAt ℝ foot v :=
  (analytic_fst _).prod ((analytic_fst _).comp (analytic_snd _))

lemma trace_an (h : AnalyticAt ℝ A 0) : AnalyticAt ℝ (traceAt A) 0 :=
  h.comp_of_eq ((analytic_fst _).prod ((analytic_snd _).prod analyticAt_const)) rfl

lemma zoom_an (w : PlaneWeight) (t L : ℕ) (z : ℝ × Space) :
    AnalyticAt ℝ (w.zoom t L) z :=
  (((analytic_fst _).fun_pow _).fun_mul ((analytic_fst _).comp (analytic_snd _))).prod
    ((((analytic_fst _).fun_pow _).fun_mul
      (((analytic_fst _).comp (analytic_snd _)).comp (analytic_snd _))).prod
    (((analytic_fst _).fun_pow _).fun_mul
      (((analytic_snd _).comp (analytic_snd _)).comp (analytic_snd _))))

lemma zoom_zero (w : PlaneWeight) (hl : 0 < L) (hv : Ground t v) :
    w.zoom t L (0,v) = 0 := by
  rcases hv with h|h
  · simp [zoom,zero_pow w.positive.ne',zero_pow w.ypos.ne',h,zero_pow hl.ne']
  simp [zoom,zero_pow w.positive.ne',zero_pow w.ypos.ne',h]

structure Part (w : PlaneWeight) (t L δ K : ℕ) (A : Space → ℝ) (p : ℝ[X])
    (U : ℝ × Space → ℝ) : Prop where
  face : w.Face δ K (traceAt A) p
  analytic : ∀ v, Ground t v → AnalyticAt ℝ U (0,v)
  value : ∀ v, Ground t v → 0 < v.1 → (0 < δ ∨ v.2.2 = 0) →
    U (0,v) = w.limitValue δ K p v.1 v.2.1
  local_eq : ∀ v, Ground t v → ∀ᶠ z in 𝓝 ((0:ℝ),v),
    z.1^K * U z = z.1^δ * A (w.zoom t L z)

lemma vertical (hA : AnalyticAt ℝ A 0) :
    ∃ B : Space → ℝ, AnalyticAt ℝ B 0 ∧
      ∀ᶠ v in 𝓝 0, A v = traceAt A (foot v) + v.2.2 * B v := by
  let join := fun u : Plane × ℝ => (u.1.1,u.1.2,u.2)
  let separate := fun v : Space => (foot v,v.2.2)
  have hj : AnalyticAt ℝ join 0 := ((analytic_fst _).comp (analytic_fst _)).prod
    (((analytic_snd _).comp (analytic_fst _)).prod (analytic_snd _))
  have hs : AnalyticAt ℝ separate 0 :=
    (foot_an _).prod ((analytic_snd _).comp (analytic_snd _))
  obtain ⟨B,hB,he,_⟩ := Division.taylor (hA.comp_of_eq hj rfl)
  refine ⟨B ∘ separate,hB.comp_of_eq hs rfl,?_⟩
  filter_upwards [hs.continuousAt.eventually he] with v hv
  exact sub_eq_iff_eq_add'.mp hv

end FastSector.PlaneWeight

end STLC3
