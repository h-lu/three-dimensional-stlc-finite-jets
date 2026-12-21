/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowVolume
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A A₁ A₂ A₃ : E → State} {o : E}

lemma vol_an (F : Frame) (h₁ : AnalyticAt ℝ A₁ o) (h₂ : AnalyticAt ℝ A₂ o)
    (h₃ : AnalyticAt ℝ A₃ o) :
    AnalyticAt ℝ (fun u => vol F (A₁ u) (A₂ u) (A₃ u)) o := by
  have h {A B : E → State} (ha : AnalyticAt ℝ A o) (hb : AnalyticAt ℝ B o) :
      AnalyticAt ℝ (fun u => MonotoneChart.area F (A u) (B u)) o :=
    det_family ((F.P.analyticAt _).comp ha) ((F.P.analyticAt _).comp hb)
  exact (((h h₁ h₂).fun_mul ((F.Z.analyticAt _).comp h₃)).fun_add
    ((h h₂ h₃).fun_mul ((F.Z.analyticAt _).comp h₁))).fun_add
      ((h h₃ h₁).fun_mul ((F.Z.analyticAt _).comp h₂))

lemma project_an (h₁ : AnalyticAt ℝ A₁ o) (h₂ : AnalyticAt ℝ A₂ o) (h₃ : AnalyticAt ℝ A₃ o)
    (h : AnalyticAt ℝ A o) (hn : vol F (A₁ o) (A₂ o) (A₃ o) ≠ 0) :
    AnalyticAt ℝ (fun u => project F (A₁ u) (A₂ u) (A₃ u) (A u)) o := by
  have hd := vol_an F h₁ h₂ h₃
  exact ((vol_an F h h₂ h₃).fun_div hd hn).prod (((vol_an F h h₃ h₁).fun_div hd hn).prod
    ((vol_an F h h₁ h₂).fun_div hd hn))

lemma vol_tame (F : Frame) (h₁ : Func A₁) (h₂ : Func A₂) (h₃ : Func A₃) :
    Func (fun u => vol F (A₁ u) (A₂ u) (A₃ u)) := by
  have hp {A : E → State} (h : Func A) (j : Fin 2) : Func (fun u => F.P (A u) j) :=
    (Func.linear (EuclideanSpace.proj j : Plane →L[ℝ] ℝ)).comp ((Func.linear F.P).comp h)
  have h {A B : E → State} (ha : Func A) (hb : Func B) :
      Func (fun u => MonotoneChart.area F (A u) (B u)) :=
    ((hp ha 0).mul (hp hb 1)).sub ((hp ha 1).mul (hp hb 0))
  exact (((h h₁ h₂).mul ((Func.linear F.Z).comp h₃)).add
    ((h h₂ h₃).mul ((Func.linear F.Z).comp h₁))).add ((h h₃ h₁).mul ((Func.linear F.Z).comp h₂))

lemma project_tame (F : Frame) (h₁ : Func A₁) (h₂ : Func A₂)
    (h₃ : Func A₃) (h : Func A) :
    Func (fun u => project F (A₁ u) (A₂ u) (A₃ u) (A u)) := by
  have hd := vol_tame F h₁ h₂ h₃
  exact ((vol_tame F h h₂ h₃).div hd).prod (((vol_tame F h h₃ h₁).div hd).prod
    ((vol_tame F h h₁ h₂).div hd))

lemma project_zero (F : Frame) (x y z : State) : project F x y z 0 = 0 := by
  simp [project,vol,MonotoneChart.area,det,Prod.zero_eq_mk]

end Coupled
end STLC3
