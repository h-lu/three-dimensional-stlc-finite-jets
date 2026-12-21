/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TubeProject
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Coupled
open Tame Tame.Radius MonotoneChart Turn ArcFlow
variable {m n k l j : ℕ} {F : Frame} {X : System m} {u v : Input m}
    {x y z e r q : State} {V W : Field} {a b d c s t : ℝ}
    {Q R U : ℝ → State} {f g h p : ℝ → ℝ} {N : ℝ → Axis}

variable {S : Ground F}

variable {B : Leg S X u} {D : Leg S X v}

variable {p₀ p₁ p₂ p₃ : State} {w : Space}

open Tube
/-- The parameters are the initial point and the two already scaled
translation vectors. The family is independent of the arc and the orders. -/
abbrev Data := State × State × State
abbrev Domain := Data × Space

def depart (z : Domain) : Start :=
  (z.2.2.2,z.1.1+(z.2.1 • z.1.2.1 + z.2.2.1 • z.1.2.2))

lemma depart_an : AnalyticAt ℝ depart 0 := by
  have hl := analytic_fst (0:Domain)
  have hr := analytic_snd (0:Domain)
  have hp := (analytic_snd _).comp hl
  have hs := (analytic_snd _).comp hr
  exact ((analytic_snd _).comp hs).prod (((analytic_fst _).comp hl).fun_add
    ((((analytic_fst _).comp hr).fun_smul ((analytic_fst _).comp hp)).fun_add
      (((analytic_fst _).comp hs).fun_smul ((analytic_snd _).comp hp))))

lemma depart_zero : depart 0 = 0 := by simp [depart,Prod.zero_eq_mk]

def run (X : System m) (hu : InCube u) (z : Domain) :=
  Function.uncurry (X.evolve hu) (depart z)

def vector (X : System m) (hu : InCube u) (v : Input m) (z : Domain) :=
  (X.velocity u (run X hu z),
   dflow X hu (depart z) (0,z.1.2.1),
   dflow X hu (depart z) (0,z.1.2.2),
   X.velocity v (run X hu z))

lemma vector_an (X : System m) (hu : InCube u) (v : Input m) :
    AnalyticAt ℝ (vector X hu v) 0 := by
  have hr : AnalyticAt ℝ (run X hu) 0 := (X.evolve_analytic hu).comp_of_eq depart_an depart_zero
  have hz : run X hu 0 = 0 := by rw [run,depart_zero]; exact X.evolve_zero hu
  have hd := (X.evolve_analytic hu).fderiv.comp_of_eq depart_an depart_zero
  have hp := (analytic_snd _).comp (analytic_fst (0:Domain))
  exact ((X.velocity_analytic u).comp_of_eq hr hz).prod
    ((analytic_eval hd (analyticAt_const.prod ((analytic_fst _).comp hp))).prod
      ((analytic_eval hd (analyticAt_const.prod ((analytic_snd _).comp hp))).prod
        ((X.velocity_analytic v).comp_of_eq hr hz)))

structure Model (F : Frame) (X : System m) (hu : InCube u) (v : Input m) where
  value : Domain → Space
  tame : Func value
  eq : ∀ᶠ z in 𝓝 (0:Domain),
    value z = project F (X.velocity u (run X hu z))
      (dflow X hu (depart z) (0,z.1.2.1)) (dflow X hu (depart z) (0,z.1.2.2))
      (X.velocity v (run X hu z))

theorem model (F : Frame) (X : System m) (hu : InCube u) (v : Input m) :
    Nonempty (Model F X hu v) := by
  obtain ⟨A,hA,he⟩ := analytic_germ (vector_an X hu v)
  have h₂ := Func.snd.comp hA
  have h₃ := Func.snd.comp h₂
  refine ⟨⟨_,project_tame F (Func.fst.comp hA) (Func.fst.comp h₂)
    (Func.fst.comp h₃) (Func.snd.comp h₃),?_⟩⟩
  filter_upwards [he] with z hz
  simp only [← hz]
  rfl

end Coupled
end STLC3
