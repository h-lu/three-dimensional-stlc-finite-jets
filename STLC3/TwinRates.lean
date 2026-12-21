/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TwinOrder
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

namespace Contact
variable (H : Contact D V k c e)
include H

lemma exchange {u : ℝ} (hf : AnalyticAt ℝ f 0) (h₀ : fderiv ℝ f 0 = 0)
    (hu : Leading (k+1) (f ∘ D.core) u) :
    Leading (k+1) (f ∘ V.core) u := by
  obtain ⟨v,hv⟩ := H.separation
  have hd := hv.difference hf D.core_analytic V.core_analytic D.core_zero V.core_zero
  rw [h₀,zero_apply] at hd
  have he := hu.sub hd
  rw [sub_zero] at he
  exact he.congr (Eventually.of_forall fun x => sub_sub_cancel _ _)

lemma swap : Contact V D k c (-e) := by
  refine ⟨H.twin.swap,H.pos,H.rise,?_,?_⟩
  · apply (H.exchange (total_analytic D V) H.twin.total_slow H.sum).congr
    exact Eventually.of_forall fun _ => add_comm _ _
  apply (H.exchange (gap_analytic D V) (gap_slow D V) H.height).neg.congr
  exact Eventually.of_forall fun _ => neg_sub _ _

lemma switch_core {u : ℝ} (hf : AnalyticAt ℝ f 0) (hu : Leading k (f ∘ V.core) u) :
    Leading k (f ∘ D.core) u := by
  obtain ⟨v,hv⟩ := H.separation
  have hd := hv.difference hf D.core_analytic V.core_analytic D.core_zero V.core_zero
  have he := (hd.mono (Nat.lt_succ_self k)).add hu
  rw [zero_add] at he
  exact he.congr (Eventually.of_forall fun _ => sub_add_cancel _ _)

lemma axis_speed : Leading k (rate X i V.Y.A ∘ D.core)
    (rate X i D.Y.T 0 * (((k:ℝ)+1)*c)) :=
  D.core_order V.Y.axis H.across.1

lemma time_speed : Leading k (rate X j D.Y.A ∘ D.core)
    (rate X j V.Y.T 0 * (((k:ℝ)+1)*c)) :=
  H.switch_core (rate_analytic X j D.Y.axis) H.swap.axis_speed

lemma height_rate : Leading k (rate X j D.Y.Z ∘ D.core)
    (rate X j V.Y.T 0 * (((k:ℝ)+1)*e)) := by
  apply H.switch_core (rate_analytic X j D.Y.height)
  have he := H.swap.across.2
  rw [neg_neg] at he
  exact V.core_order D.Y.height he

end Contact
end Twin
end MonotoneChart
end STLC3
