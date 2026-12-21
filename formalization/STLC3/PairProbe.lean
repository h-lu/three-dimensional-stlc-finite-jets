/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RelativePlot
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

variable {L : Axis}


open Tame.Radius
variable {f : ℝ → ℝ} {g : Displacement} {S : Shape f}

variable {s r b' : ℝ}


/-- A centered two-letter experiment. The initial radius is shifted
back by half the first order radial displacement. -/
structure Probe (F : Frame) (a : ℝ) (f : ℝ → ℝ) (V W : Field) (g : Displacement) where
  shape : Shape f
  sec : Secant shape
  jet : PairJet V W g
  tangent : ∀ᶠ q in 𝓝 0, T F a (V q) = 0

namespace Probe
variable (D : Probe F a f V W g)

def rad (s : ℝ) := s^D.shape.d
def center (s : ℝ) := D.shape.plot F a (s,0)
def rate (s : ℝ) := -(Y F (V (D.center s))) / 2
def left (z : ℝ × ℝ) := z.2 * D.rate z.1
def start (z : ℝ × ℝ) := D.shape.plot F a (z.1,D.left z)
def input (z : ℝ × ℝ) := (D.start z,D.rad z.1*z.2)
def value (z : ℝ × ℝ) := g (D.input z)
def right (z : ℝ × ℝ) := D.left z + z.2 * Y F (D.value z)
def ends (z : ℝ × ℝ) := (z.1,D.right z,D.left z)
def effect (z : ℝ × ℝ) := normal F (D.sec.C (D.ends z)) (D.value z)

@[simp] lemma rad_zero : D.rad 0 = 0 := zero_pow D.shape.pos.ne'
@[simp] lemma center_zero : D.center 0 = 0 := D.shape.plot_zero _ _
@[simp] lemma left_zero (s : ℝ) : D.left (s,0) = 0 := zero_mul _
@[simp] lemma start_zero (s : ℝ) : D.start (s,0) = D.center s := by simp [start,center]
@[simp] lemma input_zero (s : ℝ) : D.input (s,0) = (D.center s,0) := by simp [input]
@[simp] lemma right_zero (s : ℝ) : D.right (s,0) = 0 := by simp [right]
@[simp] lemma ends_zero (s : ℝ) : D.ends (s,0) = (s,0,0) := by simp [ends]

lemma rad_analytic : AnalyticAt ℝ D.rad 0 := analyticAt_id.fun_pow _

lemma center_analytic : AnalyticAt ℝ D.center 0 :=
  (D.shape.plot_analytic F a).comp (f := fun s => (s,0)) (analyticAt_id.prod analyticAt_const)

lemma center_tends : Tendsto D.center (𝓝 0) (𝓝 0) := by
  simpa using D.center_analytic.continuousAt.tendsto

lemma rate_analytic : AnalyticAt ℝ D.rate 0 := by
  have h : AnalyticAt ℝ V (D.center 0) := by rw [center_zero]; exact D.jet.regular
  exact ((Y F).analyticAt _ |>.comp (h.comp D.center_analytic)).fun_neg.fun_div
    analyticAt_const (by norm_num)

lemma left_analytic : AnalyticAt ℝ D.left 0 := by
  have hr : AnalyticAt ℝ D.rate (0:ℝ × ℝ).1 := D.rate_analytic
  have he := hr.comp (f := Prod.fst) (analytic_fst (0:ℝ × ℝ))
  exact (analytic_snd _).fun_mul he

lemma start_analytic : AnalyticAt ℝ D.start 0 := by
  have h : AnalyticAt ℝ (D.shape.plot F a) ((0:ℝ),D.left 0) := by
    rw [show D.left 0 = 0 from D.left_zero _]
    exact D.shape.plot_analytic F a
  exact h.comp (f := fun z : ℝ × ℝ => (z.1,D.left z)) ((analytic_fst _).prod D.left_analytic)

lemma input_analytic : AnalyticAt ℝ D.input 0 :=
  D.start_analytic.prod ((D.rad_analytic.comp (f := Prod.fst)
    (analytic_fst _)).fun_mul (analytic_snd _))

@[simp] lemma input_origin : D.input 0 = 0 := by
  rw [show (0:ℝ × ℝ) = (0,0) from rfl,input_zero,center_zero]
  rfl

lemma value_analytic : AnalyticAt ℝ D.value 0 :=
  (show AnalyticAt ℝ g (D.input 0) by rw [input_origin]; exact D.jet.analytic).comp D.input_analytic

lemma right_analytic : AnalyticAt ℝ D.right 0 :=
  D.left_analytic.fun_add ((analytic_snd _).fun_mul
    ((Y F).analyticAt _ |>.comp D.value_analytic))

lemma ends_analytic : AnalyticAt ℝ D.ends 0 :=
  (analytic_fst _).prod (D.right_analytic.prod D.left_analytic)

lemma effect_analytic : AnalyticAt ℝ D.effect 0 := by
  have h : AnalyticAt ℝ D.sec.C (D.ends 0) := by
    rw [show (0:ℝ × ℝ) = (0,0) from rfl,ends_zero]
    exact D.sec.regular
  exact ((F.Z.analyticAt _).comp D.value_analytic).fun_sub
    ((h.comp D.ends_analytic).fun_mul ((Y F).analyticAt _ |>.comp D.value_analytic))

lemma center_eq : ∀ᶠ s in 𝓝[>] (0:ℝ), D.center s = graph F a f (D.rad s) :=
  D.shape.plot_center F a

lemma value_zero : ∀ᶠ s in 𝓝 0, D.value (s,0) = V (D.center s) := by
  filter_upwards [D.center_tends.eventually D.jet.base] with s hs
  rw [value,input_zero,hs]

lemma effect_zero : ∀ᶠ s in 𝓝[>] (0:ℝ), D.effect (s,0) = residue F a f V (D.rad s) := by
  filter_upwards [D.center_eq,D.sec.slope,D.value_zero.filter_mono nhdsWithin_le_nhds]
    with s he hs hv
  rw [effect,ends_zero,hv,he,hs]
  rfl

end Probe

end Cut
end System
end STLC3
