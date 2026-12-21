/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AnchorSign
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

variable {A Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {T φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

structure Opposed (F : Frame) (X : System m) (i j : Label m) (Q : ℝ → State) (b : ℝ) : Prop where
  adverse : ∃ N, Adverse F X i j Q N
  left : Nonempty (Offset F X i Q b)
  right : Nonempty (Offset F X j Q b)
  cross : ∀ᶠ s in 𝓝[>] (0:ℝ), area F (radial Q s) (X.vertex i (Q s)) *
    area F (radial Q s) (X.vertex j (Q s)) < 0

lemma signs {s t x y D : ℝ} (ha : 0 < D*s*x) (hb : 0 < -D*t*y) (hc : x*y < 0) :
    0 < s*t := by
  have hd : 0 < D^2 := sq_pos_of_ne_zero (by rintro rfl; simp at ha)
  have h : 0 < (s*t) * (D^2 * -(x*y)) := by
    convert mul_pos ha hb using 1
    ring
  exact pos_of_mul_pos_left h (mul_pos hd (neg_pos.mpr hc)).le

namespace Anchor
variable (U : Anchor F X i (X.vertex j 0)) (V : Anchor F X j (X.vertex i 0))

lemma orient (h : Opposed F X i j Q b) :
    (Dial (U.T ∘ Q) ∧ Dial (V.T ∘ Q)) ∨ (Dial (U.reverse.T ∘ Q) ∧ Dial (V.reverse.T ∘ Q)) := by
  obtain ⟨O⟩ := h.left
  obtain ⟨O'⟩ := h.right
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < U.T (Q s) * V.T (Q s) := by
    filter_upwards [O.sign U,O'.sign V,h.cross] with s h₁ h₂ h₃
    have hh : area F (X.vertex i 0) (X.vertex j 0) = -area F (X.vertex j 0) (X.vertex i 0) :=
      det_swap _ _
    rw [hh] at h₂
    exact signs h₁ h₂ h₃
  have ht := U.time.comp_of_eq O.arc O.start
  have ha := V.time.comp_of_eq O.arc O.start
  have hz : (U.T ∘ Q) 0 = 0 := by simp [O.start,U.time₀]
  have hz' : (V.T ∘ Q) 0 = 0 := by simp [O.start,V.time₀]
  rcases one.dichotomy (one.const 0) (from_analytic ht).known with hp|hp
  · left
    refine ⟨⟨ht,hz,?_⟩,⟨ha,hz',?_⟩⟩
    · filter_upwards [hp,he] with s hs hh
      exact lt_of_le_of_ne hs (left_ne_zero_of_mul hh.ne').symm
    filter_upwards [hp,he] with s hs hh
    exact pos_of_mul_pos_right hh hs
  right
  refine ⟨⟨ht.neg,neg_eq_zero.mpr hz,?_⟩,⟨ha.neg,neg_eq_zero.mpr hz',?_⟩⟩
  · exact hp.mono fun _ h => neg_pos.mpr h
  filter_upwards [hp,he] with s hs hh
  exact neg_pos.mpr (neg_of_mul_pos_right hh hs.le)

lemma bounded_of (hc : 0 ≤ C) (ht : Dial (U.T ∘ Q))
    (hv : ∀ᶠ s in 𝓝[>] (0:ℝ), |U.Z (Q s)| < C * |U.T (Q s)|) :
    U.Bounded V Q C := by
  filter_upwards [ht.positive,hv] with s hs hh
  change 0 < U.T (Q s) at hs
  rw [abs_of_pos hs] at hh
  exact hh.le.trans (mul_le_mul_of_nonneg_left (le_max_left ..) hc)

lemma bounded_reverse (hc : 0 ≤ C) (ht : Dial (U.reverse.T ∘ Q))
    (hv : ∀ᶠ s in 𝓝[>] (0:ℝ), |U.Z (Q s)| < C * |U.T (Q s)|) :
    U.reverse.Bounded V.reverse Q C := by
  apply U.reverse.bounded_of V.reverse hc ht
  simpa only [reverse,Pi.neg_apply,abs_neg] using hv

end Anchor
end MonotoneChart
end STLC3
