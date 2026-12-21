/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ScaleChange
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

variable {Y : Coordinates} {I : Space → State} {B h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

variable {s : ℝ} {n₀ k l : ℕ} {P : ℝ → State}

variable {D : Channel F X i} {V : Channel F X j}

namespace Twin

variable {c e : ℝ}

variable {M₁ M₂ g₀ : Space → ℝ} {ψ : Space → Space} {Y₂ : ℝ × ℝ}
namespace Scale

/-- Input coordinates (t,a,z) to the regularized inverse. -/
def radius (k : ℕ) (w : Space) := root (k+1) |w.1+w.2.1|
def enter (k : ℕ) (w : Space) : Space :=
  (radius k w, w.1 / radius k w^k, w.2.2 / radius k w^k)

lemma enter_tame (k : ℕ) : Func (enter k) := by
  have ha := Func.fst (E := ℝ) (F := ℝ × ℝ)
  have hb := (Func.fst (F := ℝ)).comp (Func.snd (E := ℝ) (F := ℝ × ℝ))
  have hz := (Func.snd (E := ℝ)).comp (Func.snd (E := ℝ) (F := ℝ × ℝ))
  have hr : Func (radius k) := (root_func (Nat.succ_pos k)).comp (ha.add hb)
  exact hr.prod ((ha.div (hr.pow k)).prod (hz.div (hr.pow k)))

lemma radius_pos (k : ℕ) (h : 0 < w.1 + w.2.1) : 0 < radius k w :=
  root_pos _ (abs_pos.mpr h.ne')

lemma radius_pow (k : ℕ) (h : 0 < w.1 + w.2.1) : radius k w^(k+1) = w.1 + w.2.1 := by
  rw [radius,abs_of_pos h,root_pow (Nat.succ_pos k) h.le]

lemma enter_regular (k : ℕ) (h : 0 < w.1+w.2.1) : AnalyticAt ℝ (enter k) w := by
  have ha := analytic_fst w
  have hb := (analytic_fst _).comp (analytic_snd w)
  have hz := (analytic_snd _).comp (analytic_snd w)
  have hr : AnalyticAt ℝ (radius k) w := by
    have hu := ha.fun_add hb
    have hl : AnalyticAt ℝ (root (k+1)) (w.1 + w.2.1) := real_power_analytic h _
    exact (hl.comp_of_eq hu rfl).congr ((hu.continuousAt.eventually_const_lt h).mono
      fun _ he => congrArg _ (abs_of_pos he).symm)
  have hn := pow_ne_zero k (radius_pos k h).ne'
  exact hr.prod ((ha.fun_div (hr.fun_pow k) hn).prod (hz.fun_div (hr.fun_pow k) hn))

def factor (k : ℕ) (u : ℝ) := root (k+1) (1+u)
def scaled (k : ℕ) (p : Space) : Space :=
  (p.1 * factor k p.2.1, p.1 / factor k p.2.1^k,p.1*p.2.2 / factor k p.2.1^k)

lemma factor_pos (k : ℕ) (h : 0 ≤ u) : 0 < factor k u := root_pos _ (by positivity)

lemma factor_regular (k : ℕ) (h : 0 ≤ u) : AnalyticAt ℝ (factor k) u := by
  have ha : AnalyticAt ℝ (root (k+1)) (1+u) := real_power_analytic (by positivity) _
  exact ha.comp_of_eq (analyticAt_const.fun_add analyticAt_id) rfl

lemma scaled_regular (k : ℕ) (y : ℝ × ℝ) (h : 0 ≤ y.1) :
    AnalyticAt ℝ (scaled k) (0,y) := by
  have ha := analytic_fst ((0:ℝ),y)
  have hu := (analytic_fst _).comp (analytic_snd ((0:ℝ),y))
  have hv := (analytic_snd _).comp (analytic_snd ((0:ℝ),y))
  have hg := (factor_regular k h).comp_of_eq hu rfl
  have hn := pow_ne_zero k (factor_pos k h).ne'
  exact (ha.fun_mul hg).prod ((ha.fun_div (hg.fun_pow k) hn).prod
    ((ha.fun_mul hv).fun_div (hg.fun_pow k) hn))

@[simp] lemma scaled_zero (k : ℕ) (y : ℝ × ℝ) : scaled k (0,y) = 0 := by
  simp [scaled,Prod.zero_eq_mk]

end Scale
end Twin
end MonotoneChart
end STLC3
