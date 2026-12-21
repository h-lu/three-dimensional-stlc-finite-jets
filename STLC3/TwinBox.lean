/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ChannelRate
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

variable {Y : Coordinates} {I : Space → State} {B H h : ℝ → ℝ}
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

lemma Channel.normal_size (t y z : ℝ) :
    ‖(t,y,z) - ((t,0,0):Space)‖ = max |y| |z| := by
  simp [Prod.norm_def,Real.norm_eq_abs,le_max_of_le_left (abs_nonneg y)]

lemma Channel.slow (D : Channel F X i) (ha : AnalyticAt ℝ f 0)
    (hz : fderiv ℝ f 0 = 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (0:State), |f p-f (D.core (D.Y.T p))| ≤
      ε * max |D.Y.A p| |D.Y.Z p| := by
  have hf := ha.comp_of_eq D.inv.regular D.inv.zero
  have hd : fderiv ℝ (f ∘ D.I) 0 = 0 := by
    have h : HasFDerivAt f (0:Axis) (D.I 0) := by
      rw [D.inv.zero,← hz]
      exact ha.differentiableAt.hasFDerivAt
    rw [(h.comp _ D.inv.differential).fderiv]
    rfl
  have ht := D.Y.time.continuousAt.tendsto
  rw [D.Y.base.1] at ht
  have hg : Tendsto (fun p => (D.Y.read p,D.Y.T p,(0:ℝ),(0:ℝ))) (𝓝 0) (𝓝 0) :=
    D.Y.tends.prodMk_nhds (ht.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds))
  filter_upwards [hg.eventually (small_variation hf hd hε),D.inv.reverse] with p hh he
  simp only [Function.comp_apply,he] at hh
  rw [Coordinates.read,Channel.normal_size] at hh
  exact hh

/-- Two fast flow boxes with a common longitudinal coordinate. Their
horizontal transverse differentials cancel at the origin. -/
structure Twin (D : Channel F X i) (V : Channel F X j) : Prop where
  same : D.Y.T = V.Y.T
  cancel : fderiv ℝ V.Y.A 0 = -fderiv ℝ D.Y.A 0

namespace Twin

lemma swap (h : Twin D V) : Twin V D := ⟨h.same.symm,by rw [h.cancel,neg_neg]⟩

def total (D : Channel F X i) (V : Channel F X j) (p : State) := D.Y.A p + V.Y.A p
def gap (D : Channel F X i) (V : Channel F X j) (p : State) := D.Y.Z p - V.Y.Z p

variable (D V)
lemma total_analytic : AnalyticAt ℝ (total D V) 0 := D.Y.axis.fun_add V.Y.axis
lemma gap_analytic : AnalyticAt ℝ (gap D V) 0 := D.Y.height.fun_sub V.Y.height
lemma gap_slow : fderiv ℝ (gap D V) 0 = 0 := by
  exact (D.height.sub V.height).fderiv.trans (sub_self _)

variable {D V}
lemma total_slow (h : Twin D V) : fderiv ℝ (total D V) 0 = 0 := by
  have hh := D.Y.axis.differentiableAt.hasFDerivAt.add V.Y.axis.differentiableAt.hasFDerivAt
  rw [h.cancel,add_neg_cancel] at hh
  exact hh.fderiv

end Twin
end MonotoneChart
end STLC3
