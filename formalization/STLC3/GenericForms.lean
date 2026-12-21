/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RaySection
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

def area (L N : Axis) (u v : State) := L u*N v-N u*L v

def volume (F : Frame) (u v w : State) :=
  X₀ F u*area (Y F) F.Z v w - Y F u*area (X₀ F) F.Z v w +
    F.Z u*area (X₀ F) (Y F) v w

def lie (V W : Field) (q : State) :=
  fderiv ℝ W q (V q)-fderiv ℝ V q (W q)

def determinant (F : Frame) (V W : Field) (q : State) :=
  volume F (V q) (W q) (lie V W q)

def minors (F : Frame) (V W : Field) (q : State) :=
  area (X₀ F) (Y F) (V q) (W q) ^ 2 + area (X₀ F) F.Z (V q) (W q) ^ 2 +
    area (Y F) F.Z (V q) (W q) ^ 2

lemma area_analytic (L N : Axis) (hv : AnalyticAt ℝ V 0) (hw : AnalyticAt ℝ W 0) :
    AnalyticAt ℝ (fun q => area L N (V q) (W q)) 0 :=
  (((L.analyticAt _).comp hv).fun_mul ((N.analyticAt _).comp hw)).fun_sub
    (((N.analyticAt _).comp hv).fun_mul ((L.analyticAt _).comp hw))

lemma lie_analytic (hv : AnalyticAt ℝ V 0) (hw : AnalyticAt ℝ W 0) :
    AnalyticAt ℝ (lie V W) 0 :=
  (analytic_eval hw.fderiv hv).fun_sub (analytic_eval hv.fderiv hw)

lemma det_analytic (F : Frame) (hv : AnalyticAt ℝ V 0) (hw : AnalyticAt ℝ W 0) :
    AnalyticAt ℝ (determinant F V W) 0 := by
  have h := lie_analytic hv hw
  exact ((((X₀ F).analyticAt _).comp hv).fun_mul (area_analytic _ _ hw h) |>.fun_sub
    ((((Y F).analyticAt _).comp hv).fun_mul (area_analytic _ _ hw h))).fun_add
      (((F.Z.analyticAt _).comp hv).fun_mul (area_analytic _ _ hw h))

lemma minors_analytic (F : Frame) (hv : AnalyticAt ℝ V 0) (hw : AnalyticAt ℝ W 0) :
    AnalyticAt ℝ (minors F V W) 0 :=
  (((area_analytic (X₀ F) (Y F) hv hw).fun_pow 2).fun_add
    ((area_analytic (X₀ F) F.Z hv hw).fun_pow 2)).fun_add
      ((area_analytic (Y F) F.Z hv hw).fun_pow 2)

def Preserves (F : Frame) (a : ℝ) (g : State → ℝ) :=
  (∀ᶠ z in 𝓝 (0:ℝ × ℝ), g (point F a z) = 0) → ∀ᶠ q in 𝓝 0, g q = 0

lemma preserves_of_regular {g : State → ℝ}
    (h : (∀ᶠ z in 𝓝 0, g z = 0) ∨ ¬∀ᶠ s in 𝓝 (0:ℝ), g (s • v) = 0)
    (hv : T F a v = 0) : Preserves F a g := by
  intro h₀
  rcases h with h|h
  · exact h
  exfalso
  apply h
  have ht := (tendsto_id (x := 𝓝 (0:ℝ))).smul_const (project F v)
  rw [zero_smul] at ht
  filter_upwards [ht.eventually h₀] with s hs
  rwa [← include_eq,map_smul,include_eq,restore hv] at hs

structure Generic (F : Frame) (X : System m) (a : ℝ) : Prop where
  transverse : ∀ i, X.speed (T F a) i = 0 → X.vertex i 0 = 0
  minor : ∀ i j, Preserves F a (minors F (X.vertex i) (X.vertex j))
  det : ∀ i j, Preserves F a (determinant F (X.vertex i) (X.vertex j))

end Cut
end System
end STLC3
