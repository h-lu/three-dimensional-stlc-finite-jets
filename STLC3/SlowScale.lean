/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowTrack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular Division
namespace Channel
variable {m : ℕ} {F : Frame} {X : System m} {i : Label m} (D : Channel F X i)
  {v : Input m} (hv : InCube v) {u : Input m} {t s r x z a b c e C L M : ℝ}
  {k n : ℕ} {p : Pair} {w : Space} {Q P : ℝ → State} {A B H T U Z : ℝ → ℝ}

/-- Positive leading transverse speed in the outward longitudinal direction. -/
structure Outward (D : Channel F X i) (v : Input m) (k : ℕ) (c e : ℝ) : Prop where
  rest : X.velocity v 0 = 0
  pos : 0 < k
  leading : Leading k (fun r => D.pair v (r,0)) (c,e)
  rise : 0 < c

def Along (D : Channel F X i) (v : Input m) (A H B : ℝ → ℝ) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ uIcc (A t) (B t),
    D.climb v (x,t,Singular.height H t) < speed H t * D.across v (x,t,Singular.height H t)

structure Outer (k : ℕ) (C : ℝ) (A H : ℝ → ℝ) : Prop where
  known : one.known A
  close : Tendsto A (𝓝[>] 0) (𝓝[>] 0)
  small : Tendsto (fun t => t / (A t)^k) (𝓝[>] 0) (𝓝 0)
  finite : FiniteGerm H
  bound : ∀ᶠ t in 𝓝[>] (0:ℝ), |H t| ≤ C

def InitialRate (D : Channel F X i) (v : Input m) (A H : ℝ → ℝ) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), D.climb v (A t,t,Singular.height H t) <
    speed H t * D.across v (A t,t,Singular.height H t)

def SmallEnd (k : ℕ) (B : ℝ → ℝ) :=
  ∃ L : ℝ, 0 < L ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < B t ∧ B t ^ k ≤ L*t

lemma Outer.large (h : Outer k C A H) (L : ℝ) (hp : 0 < L) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < A t ∧ L*t < A t ^ k := by
  filter_upwards [h.close.eventually_mem self_mem_nhdsWithin,
    h.small.eventually_lt_const (show 0 < 1/L by positivity)] with t ht hh
  change 0 < A t at ht
  rw [div_lt_div_iff₀ (by positivity) hp,one_mul,mul_comm] at hh
  exact ⟨ht,hh⟩

lemma monomial_range {x y : ℝ} (hy : 0 < y)
    (hs : 0 < s) (hC : 0 < C) (hL : 0 < L)
    (h₁ : (1/2:ℝ)^k < x^k) (h₂ : x^k < 2^k)
    (h₃ : C < y) (h₄ : y < 4*C) (h₅ : L*(s*(4*C)) < (1/2:ℝ)^k)
    (hr : 0 < r) :
    0 < s*r^k*y ∧ L*(s*r^k*y) < (r*x)^k ∧ (r*x)^k < (2^k/(s*C))*(s*r^k*y) := by
  have hp := pow_pos hr k
  rw [mul_pow]
  refine ⟨by positivity,?_,?_⟩
  · have hh := (mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_left h₄ hs) hL).trans (h₅.trans h₁)
    linarith only [mul_lt_mul_of_pos_left hh hp]
  field_simp
  linarith only [mul_lt_mul_of_pos_right h₂ hC,mul_lt_mul_of_pos_left h₃
    (show 0 < (2:ℝ)^k by positivity)]

end Channel
end MonotoneChart
end STLC3
