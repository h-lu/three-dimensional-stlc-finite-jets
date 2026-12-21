/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialResponse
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

namespace Channel
variable (D : Channel F X i)

variable {v w₁ : State} {W₁ : Field}

def component (f : State → ℝ) (V : Field) (q : State) := fderiv ℝ f q (V q)
def axial (V : Field) := component D.Y.T V
def transverse (V : Field) := component D.Y.A V
def vertical (V : Field) := component D.Y.Z V

def jacobian (Q : ℝ → State) (V : Field) (s : ℝ) :=
  radial (D.Y.T ∘ Q) s * D.transverse V (Q s) -
    radial (D.Y.A ∘ Q) s * D.axial V (Q s)

def advantage (Q : ℝ → State) (V : Field) (s : ℝ) :=
  radial (D.Y.Z ∘ Q) s * D.transverse V (Q s) -
    radial (D.Y.A ∘ Q) s * D.vertical V (Q s)

def normX (N : ℝ → Axis) (Q : ℝ → State) (s : ℝ) :=
  gradient D.I (D.Y.read (Q s)) (N s) (1,0,0)

def normZ (N : ℝ → Axis) (Q : ℝ → State) (s : ℝ) :=
  gradient D.I (D.Y.read (Q s)) (N s) (0,0,1)

lemma field_negative (hq : Tendsto Q (𝓝[>] 0) (𝓝 0))
    (hn : ∀ᶠ s in 𝓝[>] (0:ℝ), N s (X.vertex i (Q s)) < 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), D.normX N Q s < 0 := by
  filter_upwards [hn,hq.eventually D.inv.pulls,hq.eventually (D.axis.stationary D.Y.axis),
    hq.eventually (D.level.stationary D.Y.height),hq.eventually
      ((rate_analytic X i D.Y.time).continuousAt.eventually_const_lt D.fast)] with s hn hp ha hz ht
  have he := hp (N s) (X.vertex i (Q s))
  unfold rate at ha hz
  rw [ha,hz,gradient_eval,zero_mul,zero_mul,add_zero,add_zero] at he
  exact neg_of_mul_neg_right (he.symm.trans_lt hn) ht.le

lemma normal_balance (hq : Pointed Q)
    (hn : ∀ᶠ s in 𝓝[>] (0:ℝ), N s (radial Q s) = 0) (V : Field) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      D.advantage Q V s * D.normZ N Q s =
        radial (D.Y.A ∘ Q) s * -N s (V (Q s)) - D.jacobian Q V s * D.normX N Q s := by
  filter_upwards [hn,hq.zero.eventually D.inv.pulls,radius_deriv hq.known hq.zero D.Y.time,
    radius_deriv hq.known hq.zero D.Y.axis,radius_deriv hq.known hq.zero D.Y.height]
    with s hn hp ht ha hz
  have h := hp (N s) (radial Q s)
  have h' := hp (N s) (V (Q s))
  rw [ht,ha,hz,gradient_eval,hn] at h
  rw [gradient_eval] at h'
  rw [h',advantage,jacobian,normZ,normX,transverse,axial,vertical,component,component,component]
  linarith only [congrArg (fun r => r * fderiv ℝ D.Y.A (Q s) (V (Q s))) h]

lemma strictly_below (h : Adverse F X i j Q N)
    (ht : Dial (D.Y.A ∘ Q))
    (hj : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < D.jacobian Q (X.vertex j) s) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < D.advantage Q (X.vertex j) s := by
  have hz := D.inv.upward D.up h.pointed.zero h.normal h.unit
  have hx := D.field_negative h.pointed.zero (h.negative.mono fun _ h => h.2.1)
  have hh := D.normal_balance h.pointed (h.negative.mono fun _ h => h.1) (X.vertex j)
  filter_upwards [ht.radial_pos,h.negative,hj,hz,hx,hh] with s hp hn hj hz hx hh
  apply pos_of_mul_pos_left _ (show 0 ≤ D.normZ N Q s from hz.le)
  rw [hh]
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg hj hx).trans (mul_pos hp (neg_pos.mpr hn.2.2)))

end Channel
end MonotoneChart
end STLC3
